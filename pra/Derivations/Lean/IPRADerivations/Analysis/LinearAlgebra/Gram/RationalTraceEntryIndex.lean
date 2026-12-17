import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceRowCongruence

/-! # Two ways to verify the diagonal index of a trace comparison

For four blocks of size f it suffices to exhibit the final block of
rows as a linear combination of the others modulo q. A factor given
directly on the original lift works without a prescribed row order. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants

open_ipra
open RationalSymmetricFactorization (symmetric positivePivots)

inductive EntryIndex (n : ℕ) where
  | factor (a : EntryFactor n)
  | rows (a : EntryCongruence n)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {P H U J O j t τ T M N f F q c d : PTm n} {a : EntryIndex n}

def EntryIndex.check (a : EntryIndex n) (R k f q : PTm n) :=
  match a with
  | .factor z => z.check R k (two*(two*f)) (pw q f)
  | .rows z => z.check R k (two*f+f) f q

def EntryIndex.extract (a : EntryIndex n) (k f q : PTm n) :=
  match a with
  | .factor z => z
  | .rows z => z.factor (two*f+f) f q k

theorem EntryIndex.check_extract (R k : PTm n) (ok : Γ ⊢[PRAAx] a.check R k f q) :
    Γ ⊢[PRAAx] (a.extract k f q).check R k (two*(two*f)) (pw q f) := by
  cases a with
  | factor _ => exact ok
  | rows z =>
    have dim : Γ ⊢[PRAAx] two*(two*f) ≐ (two*f+f)+f := by ipra_ring
    exact z.check_factor R k dim ok

theorem TracePair.minor_of_index (s : TracePair n) (x : Side n)
    (hf : Γ ⊢[PRAAx] le one f) (cal : Γ ⊢[PRAAx] f ≐ F) (hc : Γ ⊢[PRAAx] le one c)
    (price : Γ ⊢[PRAAx] s.priced x H (two*f) N c d) :
    let b := s.v*(two*f)
    let e := two*(two*f)
    let X := s.tested x (two*f)
    (Γ ⊢[PRAAx] symmetric P b) → (Γ ⊢[PRAAx] positivePivots P b) →
    (Γ ⊢[PRAAx] X.valid P H U U J O b j t e τ T M N f) →
    (Γ ⊢[PRAAx] a.check x.entries x.cut.q f q) → (Γ ⊢[PRAAx] le (pw q F) (X.minorValue H b e)) := by
  intro b e X sp pp valid test
  have eq : Γ ⊢[PRAAx] pw q f ≐ pw q F := by ipra_rw [cal]
  exact le_congr eq (.eqRefl _) (s.minor_of_factor x hf hc price sp pp valid
    (EntryIndex.check_extract _ _ test))

#print axioms EntryIndex.check_extract
#print axioms TracePair.minor_of_index

end LeanProofs.IPRA.Analysis.PairedDiscriminants
