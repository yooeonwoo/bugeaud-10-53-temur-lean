module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace Bugeaud53.Temur

/-- The matrix of an increasing continued-fraction cylinder. -/
structure Cell where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  c_nonneg : 0 ≤ c
  c_le_d : c ≤ d
  d_pos : 0 < d
  det : a * d - b * c = 1

namespace Cell

def unit : Cell := ⟨1, 0, 0, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩

def eval (F : Cell) (t : ℝ) := (F.a * t + F.b) / (F.c * t + F.d)

def width (F : Cell) := F.eval 1 - F.eval 0

def child (F : Cell) : Bool → Cell
  | false => ⟨2*F.a + 3*F.b, 3*F.a + 5*F.b, 2*F.c + 3*F.d, 3*F.c + 5*F.d,
      by linarith [F.c_nonneg, F.d_pos], by linarith [F.c_nonneg, F.d_pos],
      by linarith [F.c_nonneg, F.d_pos], by linarith only [F.det]⟩
  | true => ⟨3*F.a + 4*F.b, 5*F.a + 7*F.b, 3*F.c + 4*F.d, 5*F.c + 7*F.d,
      by linarith [F.c_nonneg, F.d_pos], by linarith [F.c_nonneg, F.d_pos],
      by linarith [F.c_nonneg, F.d_pos], by linarith only [F.det]⟩

def phi : Bool → ℝ → ℝ
  | false, t => (2*t+3)/(3*t+5)
  | true, t => (3*t+5)/(4*t+7)

theorem phi_mem (e : Bool) {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    phi e t ∈ Set.Icc 0 1 := by
  rcases ht with ⟨h₀, h₁⟩
  cases e <;> constructor <;> dsimp [phi]
  all_goals first | positivity | apply (div_le_iff₀ (by positivity)).2; linarith

theorem eval_child (F : Cell) (e : Bool) {t : ℝ} (ht : 0 ≤ t) :
    (F.child e).eval t = F.eval (phi e t) := by
  have hc := F.c_nonneg
  have hd := F.d_pos
  cases e <;> dsimp [child, eval, phi]
  all_goals
    field_simp [show 0 < 3*t+5 by positivity, show 0 < 4*t+7 by positivity]
    ring

theorem den_pos (F : Cell) {x : ℝ} (hx : 0 ≤ x) : 0 < F.c*x + F.d :=
  add_pos_of_nonneg_of_pos (mul_nonneg F.c_nonneg hx) F.d_pos

theorem diff (F : Cell) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    F.eval y - F.eval x = (y-x)/((F.c*x+F.d)*(F.c*y+F.d)) := by
  unfold eval
  rw [div_sub_div _ _ (F.den_pos hy).ne' (F.den_pos hx).ne']
  congr 1
  · linear_combination (y-x) * F.det
  · ring

theorem width_eq (F : Cell) : F.width = 1 / (F.d * (F.c+F.d)) := by
  simpa [width] using F.diff (x := 0) (y := 1) (by norm_num) (by norm_num)

theorem width_pos (F : Cell) : 0 < F.width := by
  rw [width_eq]
  exact one_div_pos.mpr (mul_pos F.d_pos (add_pos_of_nonneg_of_pos F.c_nonneg F.d_pos))

theorem stretch (F : Cell) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
    F.width/2 * (y-x) ≤ F.eval y - F.eval x ∧
    F.eval y - F.eval x ≤ 2*F.width*(y-x) := by
  have hc := F.c_nonneg
  have hd := F.d_pos
  have hu := F.c_le_d
  have hY := F.den_pos (hx.trans hxy)
  have hX := F.den_pos hx
  have hD : 0 < F.c+F.d := by linarith
  have h₁ : (F.c*x+F.d)*(F.c*y+F.d) ≤ (F.c+F.d)*(F.c+F.d) := by
    gcongr <;> nlinarith [mul_nonneg hc (sub_nonneg.mpr (hxy.trans hy)), mul_nonneg hc (sub_nonneg.mpr hy)]
  have h₂ : F.d*F.d ≤ (F.c*x+F.d)*(F.c*y+F.d) := by gcongr <;> nlinarith [mul_nonneg hc hx, mul_nonneg hc (hx.trans hxy)]
  have h₃ : (F.c+F.d)*(F.c+F.d) ≤ 2*(F.d*(F.c+F.d)) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hu) hD.le]
  have h₄ : F.d*(F.c+F.d) ≤ 2*(F.d*F.d) := by nlinarith [mul_nonneg (sub_nonneg.mpr hu) hd.le]
  rw [F.diff hx (hx.trans hxy), F.width_eq, div_eq_inv_mul (y-x)]
  constructor
  · apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr hxy)
    field_simp
    linarith
  · apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr hxy)
    field_simp
    linarith

theorem mono (F : Cell) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : F.eval x ≤ F.eval y := by
  rw [← sub_nonneg, F.diff hx (hx.trans hxy)]
  exact div_nonneg (sub_nonneg.mpr hxy) (mul_nonneg (F.den_pos hx).le (F.den_pos (hx.trans hxy)).le)

theorem child_width (F : Cell) (e : Bool) :
    F.width/154 ≤ (F.child e).width ∧ (F.child e).width ≤ F.width/20 := by
  change F.width/154 ≤ (F.child e).eval 1 - (F.child e).eval 0 ∧ (F.child e).eval 1 - (F.child e).eval 0 ≤ F.width/20
  rw [eval_child _ _ (by norm_num), eval_child _ _ (by norm_num)]
  cases e
  · have H := F.stretch (x := 3/5) (y := 5/8) (by norm_num) (by norm_num) (by norm_num)
    norm_num [phi] at *
    constructor <;> linarith [F.width_pos]
  · have H := F.stretch (x := 5/7) (y := 8/11) (by norm_num) (by norm_num) (by norm_num)
    norm_num [phi] at *
    constructor <;> linarith [F.width_pos]

def interval (F : Cell) := Set.Icc (F.eval 0) (F.eval 1)

theorem endpoints (F : Cell) :
    (F.child false).eval 0 = F.eval (3/5) ∧ (F.child false).eval 1 = F.eval (5/8) ∧
    (F.child true).eval 0 = F.eval (5/7) ∧ (F.child true).eval 1 = F.eval (8/11) := by
  simp only [eval_child _ _ (show (0:ℝ) ≤ 0 by norm_num),
    eval_child _ _ (show (0:ℝ) ≤ 1 by norm_num)]
  norm_num [phi]

theorem margins (F : Cell) {e : Bool} {x : ℝ} (hx : x ∈ (F.child e).interval) :
    F.eval 0 + F.width/128 < x ∧ x < F.eval 1 - F.width/128 := by
  obtain ⟨hl₀, hr₀, hl₁, hr₁⟩ := F.endpoints
  obtain ⟨ha, hb⟩ := hx
  have L := (F.stretch (x := 0) (y := 3/5) (by norm_num) (by norm_num) (by norm_num)).1
  have R := (F.stretch (x := 8/11) (y := 1) (by norm_num) (by norm_num) (by norm_num)).1
  have A := F.mono (x := 3/5) (y := 5/7) (by norm_num) (by norm_num)
  have B := F.mono (x := 5/8) (y := 8/11) (by norm_num) (by norm_num)
  cases e <;> constructor <;> linarith [F.width_pos]

theorem nested (F : Cell) (e : Bool) : (F.child e).interval ⊆ F.interval := by
  intro x hx
  obtain ⟨h₁, h₂⟩ := F.margins hx
  exact ⟨by linarith [F.width_pos], by linarith [F.width_pos]⟩

theorem separated (F : Cell) {x y : ℝ} (hx : x ∈ (F.child false).interval)
    (hy : y ∈ (F.child true).interval) : x + 2*(F.width/128) < y := by
  obtain ⟨_, hr, hl, _⟩ := F.endpoints
  have A := hx.2
  have B := hy.1
  have := (F.stretch (x := 5/8) (y := 5/7) (by norm_num) (by norm_num) (by norm_num)).1
  linarith [F.width_pos]

/-- Two separated children inside one grid spacing cannot both approach the grid. -/
theorem avoid_grid (F : Cell) {Q : ℝ} (hQ : 0 < Q) (h : F.width*Q ≤ 1) :
    ∃ e : Bool, ∀ x ∈ (F.child e).interval, ∀ z : ℤ, F.width/128 < |x - z/Q| := by
  by_contra! hbad
  obtain ⟨x, hx, i, hi⟩ := hbad false
  obtain ⟨y, hy, j, hj⟩ := hbad true
  obtain ⟨hi₁, hi₂⟩ := abs_le.mp hi
  obtain ⟨hj₁, hj₂⟩ := abs_le.mp hj
  have sep := F.separated hx hy
  have hlt : (i : ℝ)/Q < j/Q := by linarith
  have hij : i < j := by exact_mod_cast (div_lt_div_iff_of_pos_right hQ).mp hlt
  have step : (i : ℝ)+1 ≤ j := by exact_mod_cast (show i+1 ≤ j by omega)
  have left := (F.margins hx).1
  have right := (F.margins hy).2
  have gap : (j:ℝ)/Q - i/Q < F.width := by
    change _ < F.eval 1 - F.eval 0
    linarith
  rw [← sub_div, div_lt_iff₀ hQ] at gap
  linarith

end Cell
end Bugeaud53.Temur
