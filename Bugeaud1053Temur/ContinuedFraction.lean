module

public import Bugeaud1053Temur.Schedule
public import Bugeaud1053Temur.SparseWords
import Mathlib.Algebra.ContinuedFractions.Computation.Translations
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

@[expose] public section

noncomputable section
namespace Bugeaud53.Temur
open GenContFract

private theorem tail_values (f : ℕ → ℝ) {x : ℝ} (hx : ∀ n, x ∈ (stage f n).interval) :
    ∃ t : ℕ → ℝ, t 0 = x ∧ (∀ n, t n ∈ Set.Ioo 0 1) ∧
      ∀ n, t n = Cell.phi (bit f n) (t (n+1)) := by
  have rep (n : ℕ) : ∃ u ∈ Set.Icc (0:ℝ) 1, (stage f n).eval u = x := by
    apply intermediate_value_Icc (zero_le_one' ℝ) _ (hx n)
    unfold Cell.eval
    apply ContinuousOn.div (by fun_prop) (by fun_prop)
    exact fun u hu => ((stage f n).den_pos hu.1).ne'
  choose t ht he using rep
  refine ⟨t, by simpa [stage,Cell.unit,Cell.eval] using he 0, ?_, ?_⟩
  · intro n
    have H := (stage f n).margins (e := bit f n) (hx (n+1))
    have hw := (stage f n).width_pos
    constructor
    · apply lt_of_le_of_ne (ht n).1
      intro eq
      have := he n
      rw [← eq] at this
      linarith
    · apply lt_of_le_of_ne (ht n).2
      intro eq
      have := he n
      rw [eq] at this
      linarith
  · intro n
    have eq := he (n+1)
    rw [next_stage, Cell.eval_child _ _ (ht (n+1)).1, ← he n] at eq
    have hφ := Cell.phi_mem (bit f n) (ht (n+1))
    have H := (stage f n).diff (ht n).1 hφ.1
    rw [eq,sub_self,eq_comm,div_eq_zero_iff] at H
    rcases H with h | h
    · linarith
    · exact False.elim (mul_ne_zero ((stage f n).den_pos (ht n).1).ne'
        ((stage f n).den_pos hφ.1).ne' h)

private def prepend (a : ℤ) (t : ℝ) := ((a:ℝ)+t)⁻¹

private theorem prepend_mem {a : ℤ} (ha : 1 ≤ a) {t : ℝ} (ht : t ∈ Set.Ioo 0 1) :
    prepend a t ∈ Set.Ioo 0 1 := by
  have ha' : (1:ℝ) ≤ a := by exact_mod_cast ha
  have h : (1:ℝ) < a+t := by linarith [ht.1]
  exact ⟨inv_pos.mpr (by linarith), inv_lt_one_of_one_lt₀ h⟩

private def second (e : Bool) : ℤ := if e then 2 else 1

private theorem phi_digits (e : Bool) {t : ℝ} (ht : 0 < t) :
    Cell.phi e t = prepend 1 (prepend (second e) (prepend 1 (prepend 1 t))) := by
  cases e <;> norm_num [Cell.phi,prepend,second] <;> field_simp <;> ring

private theorem read_digit {x t : ℝ} {n : ℕ} {p : IntFractPair ℝ} {a : ℤ}
    (hs : IntFractPair.stream x n = some p) (h : p.fr = prepend a t)
    (ha : 1 ≤ a) (ht : t ∈ Set.Ioo 0 1) :
    IntFractPair.stream x (n+1) = some ⟨a,t⟩ := by
  have hpos := (prepend_mem ha ht).1
  have H := IntFractPair.stream_succ_of_some hs (h ▸ hpos.ne')
  rw [h,prepend,inv_inv] at H
  simpa [IntFractPair.of, Int.floor_intCast_add, Int.floor_eq_zero_iff.mpr ⟨ht.1.le,ht.2⟩,
    Int.fract_intCast_add, Int.fract_eq_self.mpr ⟨ht.1.le,ht.2⟩] using H

private theorem read_four {x t : ℝ} {n : ℕ} {p : IntFractPair ℝ} (e : Bool)
    (hs : IntFractPair.stream x n = some p) (h : p.fr = Cell.phi e t)
    (ht : t ∈ Set.Ioo 0 1) :
    (∃ u, IntFractPair.stream x (n+1) = some ⟨1,u⟩) ∧
    (∃ u, IntFractPair.stream x (n+2) = some ⟨second e,u⟩) ∧
    (∃ u, IntFractPair.stream x (n+3) = some ⟨1,u⟩) ∧
    IntFractPair.stream x (n+4) = some ⟨1,t⟩ := by
  have ha : 1 ≤ second e := by cases e <;> decide
  have h₁ := prepend_mem (a := 1) le_rfl ht
  have h₂ := prepend_mem (a := 1) le_rfl h₁
  have h₃ := prepend_mem ha h₂
  have A := read_digit hs (h.trans (phi_digits e ht.1)) le_rfl h₃
  have B := read_digit A rfl ha h₂
  have C := read_digit B rfl le_rfl h₁
  have D := read_digit C rfl le_rfl ht
  exact ⟨⟨_,A⟩,⟨_,B⟩,⟨_,C⟩,D⟩

private theorem partQuot_of_stream {x : ℝ} {n : ℕ} {a : ℤ} {t : ℝ}
    (h : IntFractPair.stream x (n+1) = some ⟨a,t⟩) : Real.partQuot x n = a := by
  have H := get?_of_eq_some_of_succ_get?_intFractPair_stream h
  simp [Real.partQuot,GenContFract.partDens,H]

theorem digits_of_point (f : ℕ → ℝ) {x : ℝ} (hx : ∀ n, x ∈ (stage f n).interval) :
    x ∈ Set.Ioo 0 1 ∧ Real.partQuot x = letter (bit f) := by
  obtain ⟨t,hx₀,ht,hnext⟩ := tail_values f hx
  have hI := hx₀ ▸ ht 0
  refine ⟨hI, ?_⟩
  have start (j : ℕ) :
      ∃ a : ℤ, IntFractPair.stream x (4*j) = some ⟨a,t j⟩ := by
    induction j with
    | zero =>
      use 0
      simp [IntFractPair.stream,IntFractPair.of,Int.floor_eq_zero_iff.mpr ⟨hI.1.le,hI.2⟩,
        Int.fract_eq_self.mpr ⟨hI.1.le,hI.2⟩,hx₀]
    | succ j ih =>
      obtain ⟨a,ha⟩ := ih
      use 1
      rw [Nat.mul_succ]
      exact (read_four (bit f j) ha (hnext j) (ht (j+1))).2.2.2
  funext n
  let j := n/4
  obtain ⟨a,ha⟩ := start j
  obtain ⟨⟨u,A⟩,⟨v,B⟩,⟨w,C⟩,D⟩ := read_four (bit f j) ha (hnext j) (ht (j+1))
  have h₀ := partQuot_of_stream (n := 4*j) A
  have h₁ := partQuot_of_stream (n := 4*j+1) B
  have h₂ := partQuot_of_stream (n := 4*j+2) C
  have h₃ := partQuot_of_stream (n := 4*j+3) D
  have hj : j = n/4 := rfl
  rcases (show n%4 = 0 ∨ n%4 = 1 ∨ n%4 = 2 ∨ n%4 = 3 by omega) with h|h|h|h
  · simpa [letter,h,show 4*j = n by omega] using h₀
  · cases he : bit f j <;> simpa [letter,h,← hj,he,second,show 4*j+1 = n by omega] using h₁
  · simpa [letter,h,show 4*j+2 = n by omega] using h₂
  · simpa [letter,h,show 4*j+3 = n by omega] using h₃

end Bugeaud53.Temur
