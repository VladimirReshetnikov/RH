import IPRADerivations.Analysis.LinearAlgebra.Local.RationalClearingRestriction
import IPRADerivations.Combinatorics.WeightedTests.SpreadGaugeSplitting
import IPRADerivations.Analysis.LinearAlgebra.Gram.CrossGramBounds

/-! # A discriminant gain from restricted lattices and a pairing

The two local clearing certificates give opposite index bounds.
The cross determinant has a lower bound, and the two self
determinants have separate upper bounds. The second upper bound
allows the loss from a difference of two isometric columns. -/

set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 8500

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Gauges
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_le')
open RationalLocalClearing (restrictions restriction_dvd subst_restrictions)
open RationalIntegerNormalization (normalize)
open RationalArgmin (rationalLE)
open GaussianScalarDeterminant (scalarDet)
open GaussianRationalMetric (qnormSq)
open TerminalRowMinorGram (crossGram)
open TerminalRowGramPivotOrder (determinantValue)
open TerminalCrossGramCauchySchwarz (cross_gram_cleared)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {D G F T I J τ σ A B K L z e R r s c r' s' c' : PTm n}

def localIndex (r s c I τ : PTm n) :=
  le one I ⋏ le one τ ⋏ restrictions r s c I τ

ipra_subst localIndex

theorem index_le (h : Γ ⊢[PRAAx] localIndex r s c I τ) :
    Γ ⊢[PRAAx] le I τ :=
  dvd_le' (Common.pos_of_one_le h.andE₁)
    (restriction_dvd h.andE₁ h.andE₂.andE₁ h.andE₂.andE₂) (Common.pos_of_one_le h.andE₂.andE₁)

def indexBound (I τ : PTm n) := le I τ ⋏ le one τ

ipra_subst indexBound

theorem index_bound (h : Γ ⊢[PRAAx] localIndex r s c I τ) :
    Γ ⊢[PRAAx] indexBound I τ :=
  .andI (index_le h) h.andE₂.andE₁

theorem pairing_gain (w : PTm 2) (X Y b N x : PTm n)
    (hb : Γ ⊢[PRAAx] le one b)
    (first : Γ ⊢[PRAAx] indexBound I σ)
    (second : Γ ⊢[PRAAx] indexBound J τ)
    (left : Γ ⊢[PRAAx] splitBound D G T z I τ A K)
    (right : Γ ⊢[PRAAx] splitBound D F T z J σ B L)
    (hX : Γ ⊢[PRAAx] rationalLE (determinantValue w X b N x) (normalize (ZT.ofNat A) K))
    (hY : Γ ⊢[PRAAx] rationalLE (determinantValue w Y b N x)
      (normalize (ZT.ofNat (pw R (num 4)*B)) L))
    (low : Γ ⊢[PRAAx] rationalLE (normalize (ZT.ofNat (pw e (num 4))) one)
      (qnormSq (scalarDet (crossGram w X Y b N x) N))) :
    Γ ⊢[PRAAx] gain D G F T (e*z) R := by
  have gram := cross_gram_cleared w X Y b N x _ _ _ _ _ _ hb
    left.andE₁ right.andE₁ (le_refl one) hX hY low
  exact gain_of_splitting first.andE₁ second.andE₁ second.andE₂
    first.andE₂ left right (le_congr (.eqRefl _) (by ipra_ring) gram)

#print axioms index_le
#print axioms pairing_gain

end LeanProofs.IPRA.Analysis.PairedDiscriminants
