import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnCompanionTests
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnPackedInverse
import IPRADerivations.Algebra.FiniteFields.Words.CompanionInverse

/-! # The primary norm reduction for a prescribed irreducible polynomial

The single exception X is excluded because its companion is singular.
For all other valid polynomials the standard matrix, its inverse,
its stable prefixes and all the lower lift comparisons are internal.
The class and weight profiles, the independent frame count, the
identification of the last lift, and the top weight are inputs. -/

set_option autoImplicit false
set_option maxHeartbeats 570000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH (prime_of_test)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField (valid base)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular (belongs groupRank survivors)
open LeanProofs.IPRA.Algebra.FiniteFields (companion_inverse)
open LeanProofs.IPRA.Combinatorics.FrameMoments (profile alternatingProduct)
open LeanProofs.IPRA.Foundations.SignedGram (square)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {p d H r z : PTm n} {f : ZB} {t U R : PTm 2}

theorem standard_belongs (h : Γ ⊢[PRAAx] valid p d H)
    (hn : Γ ⊢[PRAAx] neg (d ≐ one ⋏ H ≐ zero)) (hr : Γ ⊢[PRAAx] le one r) :
    Γ ⊢[PRAAx] belongs p (d*r) one (standard p d H r) :=
  copies_belong (base h) h.andE₂.andE₁ hr (companion_inverse h hn)

def standardInputs (p d H r z : PTm n) := inputs p (d*r) d (standard p d H r) z

ipra_subst standardInputs [subst_inputs,subst_standard]

theorem norm_of_companion (h : Γ ⊢[PRAAx] valid p d H)
    (hn : Γ ⊢[PRAAx] neg (d ≐ one ⋏ H ≐ zero)) (hr : Γ ⊢[PRAAx] le one r)
    (hc : Γ ⊢[PRAAx] classWeight f p (d*r) (standardInputs p d H r z))
    (hw : Γ ⊢[PRAAx] profile f t (pw p d) r (survivors p (d*r) one) (standardInputs p d H r z))
    (ha : Γ ⊢[PRAAx] frameCounts f t p d r (standard p d H r) z)
    (he : Γ ⊢[PRAAx] companionTests f U R p d H r z)
    (ht : Γ ⊢[PRAAx] ZT.eq
      (f.val (groupRank p (d*r) one (standard p d H r)) (standardInputs p d H r z))
      (alternatingProduct (pw p d) (pred r))) :
    Γ ⊢[PRAAx] ZT.eq (ZT.ofNat (monus (pw p (d*r)) one) *
      (square f).sum (survivors p (d*r) one) (standardInputs p d H r z))
      (ZT.ofNat (r * survivors p (d*r) one)) :=
  norm_of_intertwiners (prime_of_test h.andE₁) h.andE₂.andE₁ hr (standard_belongs h hn hr)
    hc hw ha (proper_of_companion h hr he) ht

#print axioms standard_belongs
#print axioms norm_of_companion

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames
