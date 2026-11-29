module

public import Bugeaud1053Temur.Cylinders
public import Bugeaud1053Temur.Defs
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Log
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp

@[expose] public section

noncomputable section
namespace Bugeaud53.Temur

def base (n : ℕ) := (n+1).factorization 2 + 2
def slot (v m : ℕ) := 2^v*(2*m+1) - 1

private theorem slot_add_one (v m : ℕ) : slot v m + 1 = 2^v*(2*m+1) :=
  Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (by positivity))

private theorem slot_succ (v m : ℕ) : slot v (m+1) = slot v m + 2^(v+1) := by
  have A := slot_add_one v (m+1)
  have B := slot_add_one v m
  rw [pow_succ]
  nlinarith

private theorem base_slot (v m : ℕ) : base (slot v m) = v+2 := by
  rw [base, slot_add_one, Nat.factorization_mul (by positivity) (by positivity)]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ 2 ∣ 2*m+1 by omega)]

def level (b : ℕ) (F : Cell) := Nat.log b ⌊1/F.width⌋₊

def Safe (b : ℕ) (F : Cell) (e : Bool) :=
  ∀ x ∈ (F.child e).interval, ∀ z : ℤ, F.width/128 < |x - z / (b:ℝ)^level b F|

private theorem exists_safe {b : ℕ} (hb : 2 ≤ b) (F : Cell) (hw : F.width ≤ 1) :
    ∃ e, Safe b F e := by
  have h₀ := F.width_pos
  have hfloor : 0 < ⌊1/F.width⌋₊ := Nat.floor_pos.mpr ((le_div_iff₀ h₀).mpr (by simpa))
  have H := Nat.pow_log_le_self b hfloor.ne'
  have H' : (b:ℝ)^level b F ≤ (⌊1/F.width⌋₊:ℝ) := by exact_mod_cast H
  apply F.avoid_grid (Q := (b:ℝ)^level b F) (by positivity)
  rw [mul_comm]
  exact (le_div_iff₀ h₀).mp (H'.trans (Nat.floor_le (by positivity)))

/-- The base 4 schedule is redundant because powers of 4 are powers of 2. -/
def chooseChild (f : ℕ → ℝ) (n : ℕ) (F : Cell) : Bool := by
  classical
  exact if base n = 4 then decide (f (n/8) ∈ (F.child false).interval)
    else if h : ∃ e, Safe (base n) F e then h.choose else false

def stage (f : ℕ → ℝ) : ℕ → Cell
  | 0 => Cell.unit
  | n+1 => (stage f n).child (chooseChild f n (stage f n))

def bit (f : ℕ → ℝ) (n : ℕ) := chooseChild f n (stage f n)

theorem next_stage (f : ℕ → ℝ) (n : ℕ) :
    stage f (n+1) = (stage f n).child (bit f n) := rfl

private theorem width_start (f : ℕ → ℝ) : (stage f 0).width = 1 := by
  norm_num [stage,Cell.unit,Cell.width_eq]

private theorem shrinks (f : ℕ → ℝ) (n : ℕ) : (stage f n).width * (n+1 : ℕ) ≤ 1 := by
  induction n with
  | zero => simp [width_start]
  | succ n ih =>
    have H := ((stage f n).child_width (bit f n)).2
    rw [next_stage]
    push_cast at *
    calc
      _ ≤ ((stage f n).width/20) * ((n:ℝ)+1+1) := by gcongr
      _ ≤ (stage f n).width * ((n:ℝ)+1) := by nlinarith [mul_nonneg (stage f n).width_pos.le (Nat.cast_nonneg (α := ℝ) n), (stage f n).width_pos]
      _ ≤ _ := ih

private theorem loss (f : ℕ → ℝ) (n t : ℕ) :
    (stage f n).width ≤ (stage f (n+t)).width * 154^t := by
  induction t with
  | zero => simp
  | succ t ih =>
    have H := ((stage f (n+t)).child_width (bit f (n+t))).1
    have H' : (stage f (n+t)).width ≤ (stage f (n+t+1)).width*154 := by
      rw [next_stage]; linarith
    calc
      _ ≤ (stage f (n+t)).width * 154^t := ih
      _ ≤ _ := by
        calc
          _ ≤ ((stage f (n+t+1)).width*154) * 154^t :=
            mul_le_mul_of_nonneg_right H' (by positivity)
          _ = (stage f (n+(t+1))).width * 154^(t+1) := by rw [pow_succ]; ac_rfl

theorem exists_point (f : ℕ → ℝ) : ∃ x : ℝ, ∀ n, x ∈ (stage f n).interval := by
  have H := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun n => (stage f n).interval) (fun n => (stage f n).nested (bit f n))
    (fun n => Set.nonempty_Icc.mpr ((stage f n).mono (by norm_num) (by norm_num)))
    isCompact_Icc (fun _ => isClosed_Icc)
  obtain ⟨x,hx⟩ := H
  exact ⟨x,Set.mem_iInter.mp hx⟩

theorem avoids_list (f : ℕ → ℝ) {x : ℝ} (hx : ∀ n, x ∈ (stage f n).interval) (m : ℕ) :
    x ≠ f m := by
  let n := slot 2 m
  have hb : base n = 4 := base_slot 2 m
  have hm : n/8 = m := by dsimp [n,slot]; omega
  have H := hx (n+1)
  rw [next_stage] at H
  by_contra he
  subst x
  classical
  by_cases hf : f m ∈ ((stage f n).child false).interval
  · have ht : bit f n = true := by simp [bit,chooseChild,hb,hm,hf]
    rw [ht] at H
    linarith [(stage f n).separated hf H, (stage f n).width_pos]
  · have ht : bit f n = false := by simp [bit,chooseChild,hb,hm,hf]
    exact hf (ht ▸ H)

private theorem small_grid {b : ℕ} (hb : 2 ≤ b) {n : ℕ} (hn : base n = b) (h4 : b ≠ 4)
    (f : ℕ → ℝ) {x : ℝ} (hx : x ∈ (stage f (n+1)).interval)
    {k : ℕ} (hk : (b:ℝ)^k * (stage f n).width ≤ 1) :
    (b:ℝ)^k * (stage f n).width / 128 < distToNearestInt ((b:ℝ)^k*x) := by
  let F := stage f n
  have hw := F.width_pos
  have hq : 1 ≤ (b:ℝ)^k := one_le_pow₀ (by exact_mod_cast (show 1 ≤ b by omega))
  have hF : F.width ≤ 1 := le_trans (by simpa using mul_le_mul_of_nonneg_right hq hw.le) hk
  have ex := exists_safe hb F hF
  have he : Safe b F (bit f n) := by
    classical
    simpa [bit,chooseChild,hn,h4,ex,F] using ex.choose_spec
  have hk' : b^k ≤ ⌊1/F.width⌋₊ := Nat.le_floor (by
    rw [Nat.cast_pow]; exact (le_div_iff₀ hw).mpr hk)
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (Nat.le_log_of_pow_le (by omega : 1 < b) hk')
  change level b F = k+j at hj
  let z := round ((b:ℝ)^k*x)
  have hnear := he x hx (z*(b:ℤ)^j)
  rw [hj, pow_add, Int.cast_mul, Int.cast_pow, Int.cast_natCast] at hnear
  have hb' : 0 < (b:ℝ) := by exact_mod_cast (show 0 < b by omega)
  have hd : (z:ℝ)*(b:ℝ)^j / ((b:ℝ)^k*(b:ℝ)^j) = z/(b:ℝ)^k := by
    field_simp
  rw [hd] at hnear
  have H := mul_lt_mul_of_pos_left hnear (pow_pos hb' k)
  rw [← abs_of_pos (pow_pos hb' k)] at H
  rw [← abs_mul, abs_of_pos (pow_pos hb' k)] at H
  have id : (b:ℝ)^k * (x-z/(b:ℝ)^k) = (b:ℝ)^k*x-z := by field_simp
  rw [id] at H
  simpa [distToNearestInt,z,F,mul_div_assoc] using H

private theorem scheduled_bound (f : ℕ → ℝ) {x : ℝ} (hx : ∀ n, x ∈ (stage f n).interval)
    (v k : ℕ) (h4 : v+2 ≠ 4) :
    (154:ℝ)^(-(2^(v+2)):ℤ) < distToNearestInt (((v+2:ℕ):ℝ)^k*x) := by
  classical
  let b := v+2
  let q : ℝ := (b:ℝ)^k
  let D := 2^(v+1)
  have hq : 1 ≤ q := one_le_pow₀ (by exact_mod_cast (show 1 ≤ b by dsimp [b]; omega))
  have hw (n : ℕ) := (stage f n).width_pos
  let P (m : ℕ) := q*(stage f (slot v m)).width ≤ 1
  have existsP : ∃ m, P m := by
    use b^k
    have hslot := slot_add_one v (b^k)
    have hi : b^k ≤ slot v (b^k) + 1 := by
      rw [hslot]
      nlinarith [Nat.one_le_pow v 2 (by decide : 0 < 2)]
    calc
      _ ≤ ((slot v (b^k)+1:ℕ):ℝ)*(stage f (slot v (b^k))).width :=
        mul_le_mul_of_nonneg_right (by dsimp [q]; exact_mod_cast hi) (hw _).le
      _ ≤ _ := by simpa [mul_comm] using shrinks f (slot v (b^k))
  let m := Nat.find existsP
  let n := slot v m
  have hp : P m := Nat.find_spec existsP
  have key := small_grid (b := b) (by dsimp [b]; omega) (base_slot v m) h4 f (hx (n+1)) hp
  change q*(stage f n).width/128 < _ at key
  have recover : 1 ≤ q*(stage f n).width*(154:ℝ)^D := by
    cases h : m with
    | zero =>
      have H := loss f 0 n
      rw [width_start, zero_add] at H
      have nd : n ≤ D := by
        have hs := slot_add_one v 0
        simp only [mul_zero,zero_add,mul_one] at hs
        dsimp [n,D]; rw [h,pow_succ]; omega
      calc
        1 ≤ (stage f n).width*154^n := H
        _ ≤ q*(stage f n).width*154^D := by
          apply mul_le_mul _ (pow_le_pow_right₀ (by norm_num) nd) (by positivity)
              (mul_nonneg (by linarith) (hw n).le)
          simpa using mul_le_mul_of_nonneg_right hq (hw n).le
    | succ i =>
      have prior : ¬ P i := Nat.find_min existsP (show i < m by omega)
      have prior' : 1 ≤ q*(stage f (slot v i)).width := (lt_of_not_ge prior).le
      have H := loss f (slot v i) D
      have en : n = slot v i + D := by dsimp [n]; rw [h,slot_succ]
      rw [← en] at H
      calc
        1 ≤ _ := prior'
        _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left H (by linarith)
  have posD : 1 ≤ D := Nat.one_le_iff_ne_zero.mpr (by dsimp [D]; positivity)
  have pD : 128 ≤ (154:ℝ)^D := by
    have := pow_le_pow_right₀ (a := (154:ℝ)) (by norm_num) posD
    norm_num at this
    linarith
  have e : 2^(v+2) = D+D := by dsimp [D]; rw [pow_succ (2:ℕ) (v+1)]; omega
  apply lt_of_le_of_lt _ key
  rw [zpow_neg, show (2:ℤ)^(v+2) = ((2^(v+2):ℕ):ℤ) by push_cast; rfl, zpow_natCast, e, pow_add]
  rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
  calc
    _ ≤ (154:ℝ)^D := by simpa using pD
    _ ≤ (q*(stage f n).width)*((154:ℝ)^D*154^D) := by
      simpa [mul_assoc] using mul_le_mul_of_nonneg_right recover (by positivity : 0 ≤ (154:ℝ)^D)

theorem orbit_bound (f : ℕ → ℝ) {x : ℝ} (hx : ∀ n, x ∈ (stage f n).interval)
    (b : ℕ) (hb : 2 ≤ b) (k : ℕ) :
    (154:ℝ)^(-(2^b):ℤ) < distToNearestInt ((b:ℝ)^k*x) := by
  by_cases h4 : b = 4
  · subst b
    have H := scheduled_bound f hx 0 (2*k) (by decide)
    have eq : (4:ℝ)^k = (2:ℝ)^(2*k) := by rw [pow_mul]; norm_num
    push_cast at H ⊢
    rw [eq]
    apply lt_trans (b := (154:ℝ)^(-(2^2):ℤ)) (by norm_num)
    simpa using H
  · obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le' hb
    exact scheduled_bound f hx v k h4

end Bugeaud53.Temur
