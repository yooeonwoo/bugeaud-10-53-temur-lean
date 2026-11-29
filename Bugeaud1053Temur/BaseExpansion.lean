module

public import Bugeaud1053Temur.Entropy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section
open Real NormalNumber
namespace Bugeaud53.Temur

private def digitsBefore (b : ℕ) (x : ℝ) (n : ℕ) : ℕ := ⌊(b : ℝ)^n * x⌋₊

private theorem digitsBefore_next {b : ℕ} (hb : 2 ≤ b) {x : ℝ} (hx : x ∈ Set.Ico 0 1)
    (n : ℕ) : digitsBefore b x (n+1) = digitSeq b x n + b*digitsBefore b x n := by
  have hfract := Int.fract_eq_self.mpr hx
  have hd : digitsBefore b x (n+1) / b = digitsBefore b x n := by
    simpa [digitsBefore, pow_succ, mul_assoc, mul_left_comm, mul_comm] using
      Nat.cast_mul_floor_div_cancel (R := ℝ) (n := b) (by omega) ((b:ℝ)^n*x)
  rw [← hd]
  simpa [digitSeq, hfract, digitsBefore] using (Nat.mod_add_div (digitsBefore b x (n+1)) b).symm

private theorem excludes_zeros {b : ℕ} (hb : 2 ≤ b) {x : ℝ} (hx : x ∈ Set.Ioo 0 1)
    {δ : ℝ} (hδ : 0 < δ) (h : ∀ k : ℕ, δ < distToNearestInt ((b:ℝ)^k*x)) :
    ∃ n : ℕ, n ≠ 0 ∧ ∀ k : ℕ, ¬ ∀ i : Fin n, digitSeq b x (k+i) = 0 := by
  obtain ⟨m,hm⟩ := exists_nat_gt δ⁻¹
  let n := m+1
  have hp : δ⁻¹ < (b:ℝ)^n := hm.trans_le (by exact_mod_cast (show m ≤ b^(m+1) from (Nat.le_succ m).trans (Nat.lt_pow_self hb).le))
  refine ⟨n, by simp [n], ?_⟩
  intro k hz
  have recur (j : ℕ) (hj : j ≤ n) :
      digitsBefore b x (k+j) = b^j * digitsBefore b x k := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [← Nat.add_assoc, digitsBefore_next hb ⟨hx.1.le,hx.2⟩, hz ⟨j,by omega⟩,
        ih (by omega), pow_succ]
      ring
  have hnext := Nat.lt_floor_add_one ((b:ℝ)^(k+n)*x)
  change (b:ℝ)^(k+n)*x < (digitsBefore b x (k+n):ℝ)+1 at hnext
  rw [recur n le_rfl, Nat.cast_mul, Nat.cast_pow, pow_add] at hnext
  have hl : (digitsBefore b x k : ℝ) ≤ (b:ℝ)^k*x :=
    Nat.floor_le (mul_nonneg (by positivity) hx.1.le)
  have near := round_le ((b:ℝ)^k*x) (digitsBefore b x k : ℤ)
  simp only [Int.cast_natCast] at near
  rw [abs_of_nonneg (sub_nonneg.mpr hl)] at near
  have bad : δ < (b:ℝ)^k*x - (digitsBefore b x k:ℝ) := (h k).trans_le near
  have lower : 1 < δ * (b:ℝ)^n := (inv_lt_iff_one_lt_mul₀' hδ).mp hp
  have pw : 0 < (b:ℝ)^n := by positivity
  nlinarith only [hnext, lower, mul_lt_mul_of_pos_right bad pw]

theorem base_entropy_lt {b : ℕ} (hb : 2 ≤ b) {x : ℝ} (hx : x ∈ Set.Ioo 0 1)
    {δ : ℝ} (hδ : 0 < δ) (h : ∀ k : ℕ, δ < distToNearestInt ((b:ℝ)^k*x)) :
    Real.baseEntropy b x < (Real.log b : EReal) := by
  classical
  obtain ⟨n,hn,hmiss⟩ := excludes_zeros hb hx hδ h
  let s := digitSeq b x
  have bpos : 0 < b := by omega
  let embed (m : ℕ) (w : Word s m) (i : Fin m) : Fin b := ⟨w.val i, by
    obtain ⟨k,hk⟩ := w.property
    rw [hk]
    exact Nat.mod_lt _ bpos⟩
  have inj (m : ℕ) : Function.Injective (embed m) := by
    intro w v he
    apply Subtype.ext
    funext i
    exact congrArg (fun g : Fin m → Fin b => (g i).val) he
  let (m : ℕ) : Finite (Word s m) := Finite.of_injective _ (inj m)
  let : Fintype (Word s n) := Fintype.ofFinite _
  have less := Fintype.card_lt_of_injective_of_notMem (embed n) (inj n)
    (b := fun _ => (⟨0,bpos⟩ : Fin b)) (by
      rintro ⟨w,hw⟩
      obtain ⟨k,hk⟩ := w.property
      apply hmiss k
      intro i
      exact (hk i).symm.trans (congrArg (fun g : Fin n → Fin b => (g i).val) hw))
  have hlt : Word.count s n < b^n := by simpa [Word.count,Nat.card_eq_fintype_card] using less
  apply (Word.entropy_le s hn).trans_lt
  apply EReal.coe_lt_coe_iff.mpr
  rw [div_lt_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero hn), mul_comm (Real.log _)]
  rw [← Real.log_pow]
  exact Real.log_lt_log (by exact_mod_cast Word.count_pos s n) (by exact_mod_cast hlt)

end Bugeaud53.Temur
