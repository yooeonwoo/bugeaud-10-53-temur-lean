module

public import Bugeaud1053Temur.Defs
public import Mathlib.Analysis.Subadditive
import Mathlib.Data.Fintype.Card
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Tactic.Positivity

@[expose] public section

open Filter SymbolicDynamics
open scoped ENNReal Topology
noncomputable section
namespace Bugeaud53.Temur

/-- The type of length-`n` words occurring in a one-sided sequence. -/
def Word {A : Type*} (s : ℕ → A) (n : ℕ) :=
  {w : Fin n → A // ∃ k : ℕ, ∀ i, w i = s (k+i)}

namespace Word

variable {A : Type*} (s : ℕ → A)

instance (n : ℕ) : Nonempty (Word s n) :=
  ⟨⟨fun i => s (0+i), 0, fun _ => rfl⟩⟩

def count (n : ℕ) := Nat.card (Word s n)

theorem count_pos [∀ n, Finite (Word s n)] (n : ℕ) : 0 < count s n :=
  Nat.card_pos

def split (m n : ℕ) (w : Word s (m+n)) : Word s m × Word s n :=
  (⟨fun i => w.val (i.castAdd n), by
      obtain ⟨k,h⟩ := w.property
      exact ⟨k, fun i => h _⟩⟩,
   ⟨fun i => w.val (i.natAdd m), by
      obtain ⟨k,h⟩ := w.property
      exact ⟨k+m, fun i => by simpa [Nat.add_assoc] using h (i.natAdd m)⟩⟩)

theorem submultiplicative [∀ n, Finite (Word s n)] (m n : ℕ) :
    count s (m+n) ≤ count s m * count s n := by
  rw [count, count, count, ← Nat.card_prod]
  apply Nat.card_le_card_of_injective (split s m n)
  intro v w heq
  apply Subtype.ext
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · exact congrArg (fun p : Word s m × Word s n => p.1.val j) heq
  · exact congrArg (fun p : Word s m × Word s n => p.2.val j) heq

def logCount (n : ℕ) : ℝ := Real.log (count s n)

theorem subadd [∀ n, Finite (Word s n)] : Subadditive (logCount s) := by
  intro m n
  have hm : (0 : ℝ) < count s m := by exact_mod_cast count_pos s m
  have hn : (0 : ℝ) < count s n := by exact_mod_cast count_pos s n
  unfold logCount
  rw [← Real.log_mul hm.ne' hn.ne']
  exact Real.log_le_log (by exact_mod_cast count_pos s (m+n))
    (by exact_mod_cast submultiplicative s m n)

theorem bounded [∀ n, Finite (Word s n)] :
    BddBelow (Set.range fun n : ℕ => logCount s n / n) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨n,rfl⟩
  exact div_nonneg (Real.log_nonneg (by exact_mod_cast count_pos s n)) (by positivity)

theorem entropy_le [∀ n, Finite (Word s n)] {n : ℕ} (hn : n ≠ 0) :
    blockEntropy s ≤ (logCount s n / n : ℝ) := by
  have coeff (m : ℕ) : (blockComplexity s m).log = (logCount s m : EReal) := by
    have eq : blockComplexity s m = (count s m : ℝ≥0∞) := by
      change ENat.toENNReal (ENat.card (Word s m)) = _
      rw [ENat.card_eq_coe_natCard]
      simp [count]
    rw [eq, ← ENNReal.ofReal_natCast, ENNReal.log_ofReal_of_pos]
    · rfl
    · exact_mod_cast count_pos s m
  have h := EReal.tendsto_coe.mpr ((subadd s).tendsto_lim (bounded s))
  have eq : blockEntropy s = ((subadd s).lim : EReal) := by
    apply Tendsto.limsup_eq
    apply h.congr'
    filter_upwards [eventually_ne_atTop 0] with m hm
    rw [coeff, ← EReal.coe_coe_eq_natCast, ← EReal.coe_div]
  rw [eq, EReal.coe_le_coe_iff]
  exact (subadd s).lim_le_div (bounded s) hn

end Word

end Bugeaud53.Temur
