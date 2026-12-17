import math
import tkinter as tk
from tkinter import ttk, messagebox
from fractions import Fraction
from itertools import combinations

# -------------------- Исходные данные --------------------
PRESETS = {
    "А": ((4, 3, "max"), [(1, 2, "≤", 8), (3, 1, "≤", 6), (2, 3, "≥", 3)]),
    "Б": ((2, 3, "min"), [(1, 2, "≤", 8), (1, 1, "≤", 6), (2, 3, "≥", 6)]),
    "В": ((5, 3, "max"), [(1, 2, "≥", 4), (1, 6, "≥", 2), (2, 3, "≥", 3)]),
    "Г": ((7, 3, "min"), [(1, 7, "≤", 14), (3, 1, "≤", 6), (1, 3, "≥", 21)]),
}

BG = "#10141C"
PANEL = "#1B2330"
INPUT = "#111827"
GRID = "#303B4D"
TEXT = "#E6EDF7"
MUTED = "#9AAAC0"
BLUE = "#2457A6"
GREEN = "#4ADE80"
RED = "#FB7185"
GOLD = "#FBBF24"
COLORS = ("#60A5FA", "#C084FC", "#FBBF24", "#22D3EE", "#F472B6", "#A3E635", "#FB923C")


def number(text):
    """Точное чтение целых, десятичных чисел и дробей (например 1/3)."""
    return Fraction(str(text).strip().replace(",", "."))


def fmt(value):
    if value.denominator == 1:
        return str(value.numerator)
    # Десятичные конечные дроби показываем без округления; остальные — дробью.
    d = value.denominator
    while d % 2 == 0:
        d //= 2
    while d % 5 == 0:
        d //= 5
    if d == 1:
        from decimal import Decimal, localcontext
        with localcontext() as ctx:
            ctx.prec = max(30, len(str(abs(value.numerator))) + len(str(value.denominator)) * 4)
            return format(Decimal(value.numerator) / Decimal(value.denominator), "f")
    return str(value)


def point_text(p):
    return f"({fmt(p[0])}; {fmt(p[1])})"


def expression(a, b):
    return f"{fmt(a)}x₁ {'+' if b >= 0 else '−'} {fmt(abs(b))}x₂"


# -------------------- Математическое ядро --------------------

def canonical(rows):
    """Приведение ограничений к a*x + b*y <= c, включая x,y >= 0."""
    result = []
    for a, b, sign, c in rows:
        if sign in ("≤", "<=", "="):
            result.append((a, b, c))
        if sign in ("≥", ">=", "="):
            result.append((-a, -b, -c))
        if sign not in ("≤", "<=", "≥", ">=", "="):
            raise ValueError("Неизвестный знак ограничения")
    return result + [(Fraction(-1), Fraction(0), Fraction(0)),
                     (Fraction(0), Fraction(-1), Fraction(0))]


def intersection(line1, line2):
    """Пересечение двух прямых по формулам Крамера."""
    a, b, c = line1
    d, e, f = line2
    det = a * e - b * d
    if det == 0:
        return None
    return ((c * e - b * f) / det, (a * f - c * d) / det)


def feasible(p, constraints):
    x, y = p
    return all(a * x + b * y <= c for a, b, c in constraints)


def find_vertices(constraints):
    """Перебор всех пар границ и фильтрация по всем неравенствам."""
    points = set()
    for first, second in combinations(constraints, 2):
        p = intersection(first, second)
        if p is not None and feasible(p, constraints):
            points.add(p)
    return sorted(points)


def cross(p, q, r):
    """Знак векторного произведения: положение r относительно p->q."""
    return (q[0] - p[0]) * (r[1] - p[1]) - (q[1] - p[1]) * (r[0] - p[0])


def distance2(p, q):
    return (q[0] - p[0]) ** 2 + (q[1] - p[1]) ** 2


def jarvis(points):
    """Алгоритм Джарвиса (обход выпуклой оболочки, gift wrapping)."""
    points = sorted(set(points))
    if len(points) <= 2:
        return points
    start = points[0]
    current = start
    hull = []
    while True:
        hull.append(current)
        candidate = next(p for p in points if p != current)
        for p in points:
            turn = cross(current, candidate, p)
            if turn < 0 or (turn == 0 and distance2(current, p) > distance2(current, candidate)):
                candidate = p
        current = candidate
        if current == start:
            return hull


def recession_directions(constraints):
    """Крайние направления неограниченной ОДР.

    Для луча p + t*d (t >= 0) необходимо A*d <= 0. Из x,y >= 0
    следует d1,d2 >= 0. Ненулевое направление нормируем d1+d2=1.
    Подстановка d=(s,1-s) превращает систему в интервал для s.
    """
    lo, hi = Fraction(0), Fraction(1)
    for a, b, _ in constraints:
        k = a - b
        if k > 0:
            hi = min(hi, -b / k)
        elif k < 0:
            lo = max(lo, -b / k)
        elif b > 0:
            return []
        if lo > hi:
            return []
    return sorted({(lo, 1 - lo), (hi, 1 - hi)})


def objective(p, a, b):
    return a * p[0] + b * p[1]


def extremum(vertices, directions, a, b, mode):
    if not vertices:
        return {"status": "empty", "value": None, "points": [], "rays": []}
    slopes = [objective(d, a, b) for d in directions]
    if any(v > 0 if mode == "max" else v < 0 for v in slopes):
        return {"status": "unbounded", "value": None, "points": [], "rays": []}
    values = [objective(p, a, b) for p in vertices]
    value = max(values) if mode == "max" else min(values)
    best = [p for p, v in zip(vertices, values) if v == value]
    flat_rays = [d for d, v in zip(directions, slopes) if v == 0]
    return {"status": "multiple" if len(best) > 1 or flat_rays else "unique",
            "value": value, "points": best, "rays": flat_rays}


def solve(a, b, rows):
    # Fraction делает проверку равенств точной, без погрешностей float.
    a, b = number(a), number(b)
    rows = [(number(x), number(y), s, number(c)) for x, y, s, c in rows]
    constraints = canonical(rows)
    vertices = find_vertices(constraints)
    directions = recession_directions(constraints) if vertices else []
    return {"a": a, "b": b, "rows": rows, "constraints": constraints,
            "vertices": vertices, "directions": directions,
            "min": extremum(vertices, directions, a, b, "min"),
            "max": extremum(vertices, directions, a, b, "max")}


def clip_vertices(constraints, xmax, ymax):
    """Обрезаем область только для визуализации, не для поиска оптимума."""
    return jarvis(find_vertices(constraints + [(Fraction(1), Fraction(0), xmax),
                                               (Fraction(0), Fraction(1), ymax)]))


def visible_line(a, b, c, xmax, ymax):
    """Две точки пересечения прямой с границами видимого прямоугольника."""
    if a == 0 and b == 0:
        return []
    pts = set()
    if b != 0:
        for x in (Fraction(0), xmax):
            y = (c - a * x) / b
            if 0 <= y <= ymax:
                pts.add((x, y))
    if a != 0:
        for y in (Fraction(0), ymax):
            x = (c - b * y) / a
            if 0 <= x <= xmax:
                pts.add((x, y))
    return sorted(pts)


# -------------------- Графический интерфейс --------------------

class Application:
    def __init__(self, root):
        self.root = root
        self.root.title("САиИО • Лабораторная №4 • Вариант 18")
        self.root.geometry("1260x800")
        self.root.minsize(850, 580)
        self.root.configure(bg=BG)
        self.rows = []
        self.model = None
        self.mode = "max"
        self.xmax = self.ymax = Fraction(10)
        self.setup_style()
        self.build_ui()
        self.load_preset("А")

    def setup_style(self):
        style = ttk.Style(self.root)
        style.theme_use("clam")
        style.configure("TCombobox", fieldbackground=INPUT, background=PANEL,
                        foreground=TEXT, arrowcolor=TEXT, bordercolor=GRID, padding=4)
        style.map("TCombobox", fieldbackground=[("readonly", INPUT)],
                  foreground=[("readonly", TEXT)], selectbackground=[("readonly", INPUT)],
                  selectforeground=[("readonly", TEXT)])
        self.root.option_add("*TCombobox*Listbox.background", INPUT)
        self.root.option_add("*TCombobox*Listbox.foreground", TEXT)

    def label(self, parent, text, size=11, color=TEXT, bold=False, bg=PANEL, **kw):
        return tk.Label(parent, text=text, bg=bg, fg=color,
                        font=("Arial", size, "bold" if bold else "normal"), **kw)

    def button(self, parent, text, command, primary=False, **kw):
        return tk.Button(parent, text=text, command=command, bg=BLUE if primary else GRID,
                         fg=TEXT, activebackground="#326FC4", activeforeground=TEXT,
                         relief="flat", cursor="hand2", font=("Arial", 10, "bold"),
                         padx=9, pady=6, **kw)

    def entry(self, parent, value="", width=7):
        e = tk.Entry(parent, width=width, bg=INPUT, fg=TEXT, insertbackground=TEXT,
                     relief="flat", highlightthickness=1, highlightbackground=GRID,
                     highlightcolor=BLUE, font=("Arial", 11), justify="center")
        e.insert(0, str(value))
        return e

    @staticmethod
    def set_entry(entry, value):
        entry.delete(0, "end")
        entry.insert(0, str(value))

    def build_ui(self):
        header = tk.Frame(self.root, bg=BG)
        header.pack(fill="x", padx=18, pady=(13, 10))
        self.label(header, "Графический метод ЗЛП", 21, bold=True, bg=BG).pack(side="left")
        self.label(header, "ЛР № 4  /  Вариант 18", 11, MUTED, bg=BG).pack(side="right")

        body = tk.Frame(self.root, bg=BG)
        body.pack(fill="both", expand=True, padx=14, pady=(0, 14))
        body.columnconfigure(1, weight=1)
        body.rowconfigure(0, weight=1)

        panel = tk.Frame(body, bg=PANEL, width=360)
        panel.grid(row=0, column=0, sticky="nsew", padx=(0, 10))
        panel.pack_propagate(False)
        left = tk.Frame(panel, bg=PANEL)
        left.pack(fill="both", expand=True, padx=14, pady=12)

        self.label(left, "Исходные данные", 15, bold=True).pack(anchor="w")
        self.label(left, "Вариант 18 — готовые тесты", 10, MUTED).pack(anchor="w", pady=(8, 4))
        presets = tk.Frame(left, bg=PANEL)
        presets.pack(fill="x")
        for name in PRESETS:
            self.button(presets, name, lambda n=name: self.load_preset(n)).pack(side="left", expand=True, fill="x", padx=2)
        self.preset_label = self.label(left, "", 10, MUTED, wraplength=310, justify="left")
        self.preset_label.pack(anchor="w", pady=(5, 10))

        self.label(left, "Целевая функция", 13, bold=True).pack(anchor="w", pady=(0, 5))
        target = tk.Frame(left, bg=PANEL)
        target.pack(fill="x")
        self.label(target, "Z =").pack(side="left")
        self.obj_a = self.entry(target, 4, 6)
        self.obj_a.pack(side="left", padx=3, ipady=4)
        self.label(target, "x₁ +").pack(side="left")
        self.obj_b = self.entry(target, 3, 6)
        self.obj_b.pack(side="left", padx=3, ipady=4)
        self.label(target, "x₂ →").pack(side="left")
        self.mode_var = tk.StringVar(value="max")
        ttk.Combobox(target, textvariable=self.mode_var, values=("max", "min"),
                     state="readonly", width=5).pack(side="left", padx=4)

        self.label(left, "Ограничения", 13, bold=True).pack(anchor="w", pady=(15, 5))
        titles = tk.Frame(left, bg=PANEL)
        titles.pack(fill="x")
        for title, width in [("№", 3), ("A", 7), ("B", 7), ("Знак", 5), ("C", 7)]:
            self.label(titles, title, 10, MUTED, width=width).pack(side="left")

        # Прокручиваемый список: число ограничений не фиксировано.
        scroll_box = tk.Frame(left, bg=PANEL, height=160)
        scroll_box.pack(fill="both", expand=True, pady=(2, 6))
        self.rows_canvas = tk.Canvas(scroll_box, bg=PANEL, highlightthickness=0, height=140)
        scroll = ttk.Scrollbar(scroll_box, orient="vertical", command=self.rows_canvas.yview)
        self.rows_canvas.configure(yscrollcommand=scroll.set)
        scroll.pack(side="right", fill="y")
        self.rows_canvas.pack(side="left", fill="both", expand=True)
        self.rows_frame = tk.Frame(self.rows_canvas, bg=PANEL)
        self.rows_window = self.rows_canvas.create_window((0, 0), window=self.rows_frame, anchor="nw")
        self.rows_frame.bind("<Configure>", lambda e: self.rows_canvas.configure(scrollregion=self.rows_canvas.bbox("all")))
        self.rows_canvas.bind("<Configure>", lambda e: self.rows_canvas.itemconfigure(self.rows_window, width=e.width))

        controls = tk.Frame(left, bg=PANEL)
        controls.pack(fill="x", pady=(1, 5))
        self.button(controls, "+ Ограничение", self.add_row).pack(side="left", fill="x", expand=True, padx=(0, 3))
        self.button(controls, "− Последнее", self.remove_last).pack(side="left", fill="x", expand=True)
        self.label(left, "x₁ ≥ 0, x₂ ≥ 0 — автоматически", 10, MUTED).pack(anchor="w", pady=(2, 4))
        self.label(left, "Можно вводить отрицательные числа,\nдесятичные значения и дроби (1/3).", 9, MUTED, justify="left").pack(anchor="w")
        self.button(left, "ПОСТРОИТЬ И РЕШИТЬ", self.calculate, primary=True).pack(fill="x", pady=(9, 4))
        self.button(left, "Очистить поля", self.clear).pack(fill="x")

        right = tk.Frame(body, bg=BG)
        right.grid(row=0, column=1, sticky="nsew")
        toolbar = tk.Frame(right, bg=PANEL)
        toolbar.pack(fill="x", pady=(0, 7))
        self.label(toolbar, "График", 12, bold=True).pack(side="left", padx=9)
        self.button(toolbar, "−", lambda: self.zoom(Fraction(5, 4))).pack(side="left", padx=2, pady=5)
        self.button(toolbar, "+", lambda: self.zoom(Fraction(4, 5))).pack(side="left", padx=2, pady=5)
        self.button(toolbar, "Авто", self.auto_view).pack(side="left", padx=3)
        self.button(toolbar, "Оси", self.axis_dialog).pack(side="left", padx=3)
        self.label(toolbar, "Колесо мыши — масштаб", 9, MUTED).pack(side="right", padx=8)

        self.canvas = tk.Canvas(right, bg=BG, highlightthickness=1, highlightbackground=GRID)
        self.canvas.pack(fill="both", expand=True)
        self.canvas.bind("<Configure>", lambda e: self.draw())
        self.canvas.bind("<Button-4>", lambda e: self.zoom(Fraction(4, 5)))
        self.canvas.bind("<Button-5>", lambda e: self.zoom(Fraction(5, 4)))
        self.canvas.bind("<MouseWheel>", lambda e: self.zoom(Fraction(4, 5) if e.delta > 0 else Fraction(5, 4)))

        result = tk.Frame(right, bg=PANEL)
        result.pack(fill="x", pady=(8, 0))
        self.status = self.label(result, "Результат", 14, GREEN, bold=True, anchor="w")
        self.status.pack(fill="x", padx=12, pady=(9, 3))
        text_frame = tk.Frame(result, bg=PANEL)
        text_frame.pack(fill="x", padx=12, pady=(0, 9))
        self.result = tk.Text(text_frame, height=8, bg=INPUT, fg=TEXT, relief="flat",
                              font=("Arial", 11), wrap="word", padx=8, pady=5, state="disabled")
        bar = ttk.Scrollbar(text_frame, command=self.result.yview)
        self.result.configure(yscrollcommand=bar.set)
        bar.pack(side="right", fill="y")
        self.result.pack(side="left", fill="both", expand=True)

    def add_row(self, values=("", "", "≤", "")):
        a, b, sign, c = values
        frame = tk.Frame(self.rows_frame, bg=PANEL)
        frame.pack(fill="x", pady=3)
        marker = self.label(frame, "", 10, width=2)
        marker.pack(side="left")
        e1 = self.entry(frame, a, 6)
        e2 = self.entry(frame, b, 6)
        e3 = self.entry(frame, c, 6)
        e1.pack(side="left", padx=2, ipady=4)
        e2.pack(side="left", padx=2, ipady=4)
        op = tk.StringVar(value=sign)
        ttk.Combobox(frame, values=("≤", "≥", "="), textvariable=op,
                     state="readonly", width=3).pack(side="left", padx=2)
        e3.pack(side="left", padx=2, ipady=4)
        row = {"frame": frame, "marker": marker, "a": e1, "b": e2, "op": op, "c": e3}
        self.rows.append(row)
        self.button(frame, "×", lambda: self.remove_row(row)).pack(side="left", padx=2)
        self.renumber()

    def renumber(self):
        for i, row in enumerate(self.rows):
            row["marker"].configure(text=str(i + 1), fg=COLORS[i % len(COLORS)])

    def remove_row(self, row):
        row["frame"].destroy()
        self.rows.remove(row)
        self.renumber()

    def remove_last(self):
        if self.rows:
            self.remove_row(self.rows[-1])

    def reset_rows(self):
        for row in self.rows[:]:
            self.remove_row(row)

    def load_preset(self, name):
        (a, b, mode), rows = PRESETS[name]
        self.set_entry(self.obj_a, a)
        self.set_entry(self.obj_b, b)
        self.mode_var.set(mode)
        self.reset_rows()
        for row in rows:
            self.add_row(row)
        self.preset_label.configure(text=f"Загружена задача {name}. Поля можно редактировать.")
        self.calculate()

    def clear(self):
        self.set_entry(self.obj_a, "")
        self.set_entry(self.obj_b, "")
        self.mode_var.set("max")
        self.reset_rows()
        for _ in range(3):
            self.add_row()
        self.preset_label.configure(text="Ручной ввод")
        self.model = None
        self.xmax = self.ymax = Fraction(10)
        self.status.configure(text="Введите исходные данные", fg=MUTED)
        self.write_result("")
        self.draw()

    def calculate(self):
        try:
            a, b = number(self.obj_a.get()), number(self.obj_b.get())
            rows = []
            for i, row in enumerate(self.rows, 1):
                values = [row[k].get().strip() for k in ("a", "b", "c")]
                if not any(values):
                    continue
                if not all(values):
                    raise ValueError(f"Заполните все коэффициенты ограничения № {i}.")
                try:
                    x, y, c = map(number, values)
                except (ValueError, ZeroDivisionError):
                    raise ValueError(f"Некорректное число в ограничении № {i}.") from None
                rows.append((x, y, row["op"].get(), c))
            model = solve(a, b, rows)
            # Убеждаемся, что числовые масштабы пригодны для отображения Canvas.
            for p in model["vertices"]:
                for v in p:
                    if not math.isfinite(float(v)):
                        raise ValueError("Слишком большие значения для графика.")
            self.model = model
            self.mode = self.mode_var.get()
            self.show_result()
            self.auto_view()
        except (ValueError, ZeroDivisionError, OverflowError) as err:
            messagebox.showerror("Ошибка ввода", str(err) or "Проверьте коэффициенты.")

    def write_result(self, value):
        self.result.configure(state="normal")
        self.result.delete("1.0", "end")
        self.result.insert("1.0", value)
        self.result.configure(state="disabled")

    @staticmethod
    def describe_result(r, mode):
        label = f"Z_{mode}"
        if r["status"] == "empty":
            return f"{label}: нет допустимых решений"
        if r["status"] == "unbounded":
            return f"{label}: {'+∞ (максимума нет)' if mode == 'max' else '−∞ (минимума нет)'}"
        pts = ", ".join(point_text(p) for p in r["points"])
        output = f"{label} = {fmt(r['value'])}; вершины оптимума: {pts}"
        if r["status"] == "multiple":
            output += "; бесконечно много оптимальных точек"
        if r["rays"]:
            output += "; оптимальные направления: " + ", ".join(point_text(p) for p in r["rays"])
        return output

    def show_result(self):
        m = self.model
        chosen = m[self.mode]
        names = {"empty": "Нет допустимых решений", "unbounded": "Целевая функция не ограничена",
                 "unique": "Единственное оптимальное решение", "multiple": "Бесконечно много оптимальных решений"}
        heading = names[chosen["status"]]
        if chosen["value"] is not None:
            heading += f"  •  Z_{self.mode} = {fmt(chosen['value'])}"
        self.status.configure(text=heading, fg=GREEN if chosen["value"] is not None else RED)
        lines = [f"Z = {expression(m['a'], m['b'])} → {self.mode}"]
        lines.append("ОДР: " + ("пустая" if not m["vertices"] else "неограниченная" if m["directions"] else "ограниченная"))
        lines += [self.describe_result(m[k], k) for k in ("min", "max")]
        if m["vertices"]:
            lines.append("\nВершины ОДР и значения Z:")
            for i, p in enumerate(m["vertices"], 1):
                lines.append(f"P{i} {point_text(p)}  →  Z = {fmt(objective(p, m['a'], m['b']))}")
        self.write_result("\n".join(lines))

    def auto_view(self):
        max_x = max_y = Fraction(5)
        if self.model:
            m = self.model
            for x, y in m["vertices"]:
                max_x, max_y = max(max_x, x), max(max_y, y)
            # Для пустой области показываем пересечения ограничений с осями.
            if not m["vertices"]:
                for a, b, _, c in m["rows"]:
                    if a != 0 and c / a > 0:
                        max_x = max(max_x, c / a)
                    if b != 0 and c / b > 0:
                        max_y = max(max_y, c / b)
        self.xmax = max_x * Fraction(5, 4)
        self.ymax = max_y * Fraction(5, 4)
        self.draw()

    def zoom(self, factor):
        new_x, new_y = self.xmax * factor, self.ymax * factor
        if min(new_x, new_y) > Fraction(1, 10**12) and max(new_x, new_y) < 10**100:
            self.xmax, self.ymax = new_x, new_y
            self.draw()

    def axis_dialog(self):
        window = tk.Toplevel(self.root)
        window.title("Размер координатной сетки")
        window.configure(bg=PANEL)
        window.transient(self.root)
        window.grab_set()
        frame = tk.Frame(window, bg=PANEL, padx=18, pady=18)
        frame.pack()
        self.label(frame, "Правая граница x₁").grid(row=0, column=0, padx=5, pady=5)
        self.label(frame, "Верхняя граница x₂").grid(row=1, column=0, padx=5, pady=5)
        ex, ey = self.entry(frame, fmt(self.xmax), 15), self.entry(frame, fmt(self.ymax), 15)
        ex.grid(row=0, column=1, ipady=4)
        ey.grid(row=1, column=1, ipady=4)
        def apply():
            try:
                x, y = number(ex.get()), number(ey.get())
                if not (0 < x < 10**100 and 0 < y < 10**100):
                    raise ValueError("Границы должны быть положительными и меньше 10^100.")
                if float(x) == 0 or float(y) == 0:
                    raise ValueError("Слишком маленькие границы.")
                self.xmax, self.ymax = x, y
                self.draw()
                window.destroy()
            except (ValueError, ZeroDivisionError, OverflowError) as err:
                messagebox.showerror("Ошибка", str(err), parent=window)
        self.button(frame, "Применить", apply, primary=True).grid(row=2, column=0, columnspan=2, sticky="ew", pady=(10, 0))

    @staticmethod
    def grid_step(limit, pixels):
        # Подбираем шаг сетки 1, 2, 5 × 10^n без ручного списка масштабов.
        raw = float(limit) / max(2, min(12, pixels / 58))
        if raw <= 0:
            return limit
        exponent = math.floor(math.log10(raw))
        base = Fraction(10) ** exponent
        return next((base * k for k in (1, 2, 5, 10) if float(base * k) >= raw), base * 10)

    def draw(self):
        c = self.canvas
        c.delete("all")
        w, h = c.winfo_width(), c.winfo_height()
        if w < 130 or h < 120:
            return
        left, right, top, bottom = 65, w - 35, 29, h - 48
        pw, ph = right - left, bottom - top
        xmax, ymax = self.xmax, self.ymax

        def screen(p):
            return left + float(p[0] / xmax) * pw, bottom - float(p[1] / ymax) * ph

        def coordinates(points):
            return [n for p in points for n in screen(p)]

        def inside(p):
            return 0 <= p[0] <= xmax and 0 <= p[1] <= ymax

        # 1. ОДР: отдельная копия системы с границами видимого окна.
        m = self.model
        if m and m["vertices"]:
            poly = clip_vertices(m["constraints"], xmax, ymax)
            if len(poly) >= 3:
                c.create_polygon(*coordinates(poly), fill="#164B3A", outline="", width=0)
            elif len(poly) == 2:
                c.create_line(*coordinates(poly), fill=GREEN, width=6)
            elif len(poly) == 1:
                x, y = screen(poly[0])
                c.create_oval(x-5, y-5, x+5, y+5, fill=GREEN, outline="")

        # 2. Сетка и оси.
        for axis, limit, pixels in [(0, xmax, pw), (1, ymax, ph)]:
            step = self.grid_step(limit, pixels)
            for i in range(1, int(limit / step) + 1):
                v = i * step
                # Короткая подпись для очень больших/малых чисел.
                label = f"{float(v):.4g}"
                if axis == 0:
                    x, _ = screen((v, 0))
                    c.create_line(x, top, x, bottom, fill=GRID)
                    c.create_text(x, bottom+15, text=label, fill=MUTED, font=("Arial", 9))
                else:
                    _, y = screen((0, v))
                    c.create_line(left, y, right, y, fill=GRID)
                    c.create_text(left-9, y, text=label, fill=MUTED, anchor="e", font=("Arial", 9))
        c.create_line(left, bottom, right+14, bottom, fill=TEXT, width=2, arrow="last")
        c.create_line(left, bottom, left, top-13, fill=TEXT, width=2, arrow="last")
        c.create_text(left-8, bottom+15, text="0", anchor="e", fill=MUTED)
        c.create_text(right+16, bottom+19, text="x₁", fill=TEXT, font=("Arial", 12, "bold"))
        c.create_text(left-15, top-12, text="x₂", fill=TEXT, font=("Arial", 12, "bold"))
        if not m:
            return

        # 3. Прямые исходных ограничений (без условных границ окна).
        for i, (a, b, sign, rhs) in enumerate(m["rows"]):
            color = COLORS[i % len(COLORS)]
            segment = visible_line(a, b, rhs, xmax, ymax)
            if len(segment) == 2:
                c.create_line(*coordinates(segment), fill=color, width=2)
                sx, sy = screen(segment[0])
                c.create_text(min(right-8, max(left+8, sx+9)), min(bottom-9, max(top+9, sy-9)),
                              text=str(i+1), fill=color, font=("Arial", 10, "bold"))

        # 4. Оптимальная линия уровня и её допустимая часть.
        chosen = m[self.mode]
        if chosen["value"] is not None:
            level = visible_line(m["a"], m["b"], chosen["value"], xmax, ymax)
            if len(level) == 2:
                c.create_line(*coordinates(level), fill=RED, width=2, dash=(7, 4))
            if chosen["status"] == "multiple":
                a, b, v = m["a"], m["b"], chosen["value"]
                opt_poly = clip_vertices(m["constraints"] + [(a,b,v), (-a,-b,-v)], xmax, ymax)
                if len(opt_poly) >= 3:
                    c.create_polygon(*coordinates(opt_poly), outline=RED, fill="", width=3)
                elif len(opt_poly) == 2:
                    c.create_line(*coordinates(opt_poly), fill=RED, width=5)

        # 5. Истинные вершины ОДР (не вершины обрезанного изображения).
        for i, p in enumerate(m["vertices"], 1):
            if not inside(p):
                continue
            x, y = screen(p)
            optimal = p in chosen["points"]
            color = RED if optimal else GREEN
            r = 5 if optimal else 3
            c.create_oval(x-r, y-r, x+r, y+r, fill=color, outline=TEXT if optimal else color)
            label = f"P{i} {point_text(p)}"
            anchor = "e" if x > right-100 else "w"
            lx = x-9 if anchor == "e" else x+9
            ly = y+12 if y < top+16 else y-12
            c.create_text(lx, ly, text=label, anchor=anchor, fill=color, font=("Arial", 9, "bold"))

        # 6. Направление роста функции (градиент), нормированное на экран.
        a, b = m["a"], m["b"]
        if a != 0 or b != 0:
            # Направление в координатах задачи; масштаб осей учитывается.
            gx, gy = a / xmax, b / ymax
            norm = max(abs(gx), abs(gy))
            dx, dy = float(gx/norm)*pw, -float(gy/norm)*ph
            length = math.hypot(dx, dy)
            sx, sy = right-67, top+64
            c.create_line(sx, sy, sx+dx/length*36, sy+dy/length*36, fill=GOLD, width=2, arrow="last")
            c.create_text(sx, sy+22, text="Рост Z", fill=GOLD, font=("Arial", 9))

        # 7. Легенда и состояние области.
        c.create_rectangle(left+4, 8, left+15, 19, fill="#164B3A", outline=GREEN)
        c.create_text(left+21, 14, text="ОДР", fill=TEXT, anchor="w", font=("Arial", 9))
        c.create_line(left+79, 14, left+103, 14, fill=RED, width=2, dash=(5,3))
        c.create_text(left+109, 14, text="Оптимум", fill=TEXT, anchor="w", font=("Arial", 9))
        if not m["vertices"]:
            c.create_text((left+right)/2, (top+bottom)/2, text="ОДР пуста", fill=RED, font=("Arial", 18, "bold"))
        elif m["directions"]:
            c.create_text((left+right)/2, bottom+35, text="ОДР неограничена; заливка ограничена экраном", fill=MUTED, font=("Arial", 9))
        elif not clip_vertices(m["constraints"], xmax, ymax):
            c.create_text((left+right)/2, (top+bottom)/2, text="ОДР вне видимой области — нажмите «Авто»", fill=MUTED, font=("Arial", 11))


def main():
    root = tk.Tk()
    Application(root)
    root.mainloop()


if __name__ == "__main__":
    main()
