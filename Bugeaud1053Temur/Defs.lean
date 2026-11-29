module

-- Copyright 2026 The Formal Conjectures Authors. Licensed under Apache-2.0.
public import Mathlib.Algebra.ContinuedFractions.Computation.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Round
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.Data.EReal.Inv
public import Mathlib.Basic.Real.ENatENNReal
public import Mathlib.Data.Set.Card
public import Mathlib.Order.LiminfLimsup
public import Mathlib.NumberTheory.Real.Irrational

@[expose] public section

open Filter
open scoped ENNReal

noncomputable def distToNearestInt (x : ℝ) : ℝ := |x - round x|

namespace NormalNumber

noncomputable def digitSeq (b : ℕ) (x : ℝ) (n : ℕ) : ℕ :=
  ⌊(b : ℝ) ^ (n + 1) * Int.fract x⌋₊ % b

end NormalNumber

namespace SymbolicDynamics

noncomputable def blockComplexity {α : Type*} (a : ℕ → α) (n : ℕ) : ℝ≥0∞ :=
  {w : Fin n → α | ∃ k, ∀ i, w i = a (k + i)}.encard

noncomputable def blockEntropy {α : Type*} (a : ℕ → α) : EReal :=
  limsup (fun n : ℕ ↦ (blockComplexity a n).log / (n : EReal)) atTop

end SymbolicDynamics

open SymbolicDynamics

namespace Real

noncomputable def partQuot (ξ : ℝ) (n : ℕ) : ℝ :=
  ((GenContFract.of ξ).partDens.get? n).getD 0

noncomputable def cfEntropy (ξ : ℝ) : EReal := blockEntropy (partQuot ξ)

noncomputable def baseEntropy (b : ℕ) (ξ : ℝ) : EReal :=
  blockEntropy (NormalNumber.digitSeq b ξ)

end Real
