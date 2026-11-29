module

public import Bugeaud1053Temur.Entropy
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

noncomputable section
open Filter SymbolicDynamics
open scoped Topology
namespace Bugeaud53.Temur

def letter (e : ℕ → Bool) (n : ℕ) : ℝ := if n%4 = 1 ∧ e (n/4) then 2 else 1

private def code (e : ℕ → Bool) (m : ℕ) (w : Word (letter e) (4*m)) :
    Fin 4 × (Fin (m+1) → Bool) :=
  let k := w.property.choose
  (⟨k%4, Nat.mod_lt _ (by decide)⟩, fun j => e (k/4+j))

private theorem code_inj (e : ℕ → Bool) (m : ℕ) : Function.Injective (code e m) := by
  intro w v h
  let k := w.property.choose
  let l := v.property.choose
  have hr : k%4 = l%4 := congrArg (fun p : Fin 4 × (Fin (m+1) → Bool) => p.1.val) h
  have hb (j : Fin (m+1)) : e (k/4+j) = e (l/4+j) :=
    congrArg (fun p : Fin 4 × (Fin (m+1) → Bool) => p.2 j) h
  apply Subtype.ext
  funext i
  rw [w.property.choose_spec i,v.property.choose_spec i]
  change letter e (k+i) = letter e (l+i)
  have hi := i.isLt
  let j : Fin (m+1) := ⟨(k%4+i)/4,by omega⟩
  have hk : (k+i)/4 = k/4+j := by dsimp [j]; omega
  have hl : (l+i)/4 = l/4+j := by dsimp [j]; omega
  simp only [letter, hk, hl, hb j, show (k+i)%4 = (l+i)%4 by omega]

theorem sparse_entropy (e : ℕ → Bool) : blockEntropy (letter e) ≤ ((Real.log 2 / 4 : ℝ) : EReal) := by
  classical
  let embed (n : ℕ) (w : Word (letter e) n) (i : Fin n) : Bool := decide (w.val i = 2)
  have inj (n : ℕ) : Function.Injective (embed n) := by
    intro w v he
    apply Subtype.ext
    funext i
    obtain ⟨k,hk⟩ := w.property
    obtain ⟨l,hl⟩ := v.property
    have h := congrFun he i
    dsimp [embed] at h
    rw [hk,hl] at h ⊢
    unfold letter at *
    split_ifs at * <;> norm_num at *
  let (n : ℕ) : Finite (Word (letter e) n) := Finite.of_injective _ (inj n)
  have bound (m : ℕ) : Word.count (letter e) (4*m) ≤ 4*2^(m+1) := by
    simpa [Word.count,Nat.card_eq_fintype_card] using Nat.card_le_card_of_injective _ (code_inj e m)
  have approx (m : ℕ) (hm : 0 < m) :
      blockEntropy (letter e) ≤ ((Real.log 2/4 + (3*Real.log 2/4)/m : ℝ) : EReal) := by
    apply (Word.entropy_le _ (n := 4*m) (by positivity)).trans
    apply EReal.coe_le_coe_iff.mpr
    have hlog := Real.log_le_log
      (show 0 < (Word.count (letter e) (4*m):ℝ) by exact_mod_cast Word.count_pos _ _)
      (show (Word.count (letter e) (4*m):ℝ) ≤ 4*2^(m+1) by exact_mod_cast bound m)
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow,
      show (4:ℝ) = 2^2 by norm_num, Real.log_pow] at hlog
    unfold Word.logCount
    push_cast at *
    have hm' : (0:ℝ) < m := by exact_mod_cast hm
    field_simp
    nlinarith
  have hlim := (tendsto_const_div_atTop_nhds_zero_nat (3*Real.log 2/4)).const_add (Real.log 2/4)
  have lim := EReal.tendsto_coe.mpr hlim
  simp only [add_zero] at lim
  exact le_of_tendsto_of_tendsto tendsto_const_nhds lim
    ((eventually_gt_atTop 0).mono fun m hm => approx m hm)

end Bugeaud53.Temur
