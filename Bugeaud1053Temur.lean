module

public import Bugeaud1053Temur.ContinuedFraction
public import Bugeaud1053Temur.BaseExpansion
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace Bugeaud53

open Real Temur

private theorem log_quarter_lt : ((Real.log 2 / 4 : ℝ) : EReal) < (Real.log 2 : EReal) :=
  EReal.coe_lt_coe_iff.mpr (by linarith [Real.log_pos (show (1:ℝ) < 2 by norm_num)])

private theorem witnesses (f : ℕ → ℝ) :
    ∃ ξ : ℝ, Irrational ξ ∧ ξ ∈ Set.Ioo (0 : ℝ) 1 ∧
      (∀ n : ℕ, partQuot ξ n = 1 ∨ partQuot ξ n = 2) ∧
      (∀ b : ℕ, 2 ≤ b → ∀ k : ℕ,
        (154 : ℝ) ^ (-(2 ^ b) : ℤ) < distToNearestInt ((b : ℝ) ^ k * ξ)) ∧
      cfEntropy ξ ≤ ((Real.log 2 / 4 : ℝ) : EReal) ∧
      (∀ b : ℕ, 2 ≤ b → baseEntropy b ξ < (Real.log b : EReal)) ∧
      ∀ n, ξ ≠ f n := by
  obtain ⟨x,hx⟩ := exists_point f
  obtain ⟨hI,hcf⟩ := digits_of_point f hx
  have orbit := orbit_bound f hx
  refine ⟨x, ?_, hI, ?_, orbit, ?_, ?_, avoids_list f hx⟩
  · rintro ⟨q,rfl⟩
    have hd : 0 < q.den := q.den_pos
    have H := orbit (2*q.den) (by omega) 1
    have eq : (((2*q.den:ℕ):ℝ)^1*(q:ℝ)) = ((2*q.num:ℤ):ℝ) := by
      push_cast
      rw [Rat.cast_def]
      field_simp
    rw [eq, distToNearestInt, round_intCast, sub_self, abs_zero] at H
    exact (not_lt_of_ge (by positivity)) H
  · intro n
    rw [hcf,letter]
    split <;> simp
  · simpa [Real.cfEntropy,hcf] using sparse_entropy (bit f)
  · intro b hb
    exact base_entropy_lt hb hI (by positivity) (orbit b hb)

theorem problem_10_53.variants.temur :
    ∃ ξ : ℝ, Irrational ξ ∧ ξ ∈ Set.Ioo (0 : ℝ) 1 ∧
      (∀ n : ℕ, partQuot ξ n = 1 ∨ partQuot ξ n = 2) ∧
      (∀ b : ℕ, 2 ≤ b → ∀ k : ℕ,
        (154 : ℝ) ^ (-(2 ^ b) : ℤ) < distToNearestInt ((b : ℝ) ^ k * ξ)) ∧
      cfEntropy ξ ≤ ((Real.log 2 / 4 : ℝ) : EReal) ∧
      ∀ b : ℕ, 2 ≤ b → baseEntropy b ξ < (Real.log b : EReal) := by
  obtain ⟨x, hi, hI, hd, ho, hc, hb, _⟩ := witnesses (fun _ => 0)
  exact ⟨x, hi, hI, hd, ho, hc, hb⟩

theorem problem_10_53.variants.all_bases :
    ∃ ξ : ℝ, Irrational ξ ∧ cfEntropy ξ < (Real.log 2 : EReal) ∧
      ∀ b : ℕ, 2 ≤ b → baseEntropy b ξ < (Real.log b : EReal) := by
  obtain ⟨x, hi, _, _, _, hc, hb⟩ := problem_10_53.variants.temur
  exact ⟨x, hi, hc.trans_lt log_quarter_lt, hb⟩

theorem problem_10_53 :
    ∃ ξ : ℝ, Irrational ξ ∧ cfEntropy ξ < (Real.log 2 : EReal) ∧
      ∃ b : ℕ, 2 ≤ b ∧ baseEntropy b ξ < (Real.log b : EReal) := by
  obtain ⟨x, hi, hc, hb⟩ := problem_10_53.variants.all_bases
  exact ⟨x, hi, hc, 2, le_rfl, hb 2 le_rfl⟩

theorem problem_10_53.variants.uncountable :
    ¬ {ξ : ℝ | Irrational ξ ∧ cfEntropy ξ < (Real.log 2 : EReal) ∧
      ∀ b : ℕ, 2 ≤ b → baseEntropy b ξ < (Real.log b : EReal)}.Countable := by
  intro countable
  obtain ⟨f, cover⟩ := Set.countable_iff_exists_subset_range.mp countable
  obtain ⟨x, hi, _, _, _, hc, hb, hskip⟩ := witnesses f
  obtain ⟨n, hn⟩ := cover (show Irrational x ∧ cfEntropy x < (Real.log 2 : EReal) ∧
    ∀ b : ℕ, 2 ≤ b → baseEntropy b x < (Real.log b : EReal) from ⟨hi, hc.trans_lt log_quarter_lt, hb⟩)
  exact hskip n hn.symm

end Bugeaud53
