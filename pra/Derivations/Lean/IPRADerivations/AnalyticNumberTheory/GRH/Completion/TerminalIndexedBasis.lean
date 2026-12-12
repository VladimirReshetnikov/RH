import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexedIteration
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexedReadback

/-! Pay the index loss from a fixed lattice. In the original power
basis let A denote multiplication by p^a G^S. The tests are AB = BH
and BU applied to the first unit vector equals p^v times that vector.
The rational entries of B, H and U must be integral
at p. No unit determinant or integral inverse is required. -/

set_option autoImplicit false
set_option maxHeartbeats 330000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexedBasis

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (sequence_length)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianPolynomialMonicCompanion (rowShape)
open Primes (prime)
open RationalDeterminantPrimeIntegral (integralMatrix)
open RationalNormalForm (normalize_well_formed)
open TerminalCrossScalar (rows shaped)
open TerminalIndexedIteration (clears stable)
open TerminalIndexedLattice (compose integral_walk walk)
open TerminalIndexedMatrix (lift_product symm)
open TerminalIndexedColumn (join restrict)
open TerminalIndexedRatio (clock)
open TerminalLocalIndex (repetitions)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def test (p F m G S v B H U : PTm n) (a : ZT n) :=
  integralMatrix p B m ⋏ integralMatrix p H m ⋏ integralMatrix p U m ⋏
  clears p m v B U ⋏ stable p (rows F m) (rows G m) m S a.pos a.neg B H

theorem all_powers (p F G m S a b v B H U j : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (len : Γ ⊢[PRAAx] length F ≐ m) (hf : Γ ⊢[PRAAx] rowShape F m zero)
    (ib : Γ ⊢[PRAAx] integralMatrix p B m) (ih : Γ ⊢[PRAAx] integralMatrix p H m)
    (iu : Γ ⊢[PRAAx] integralMatrix p U m)
    (base : Γ ⊢[PRAAx] clears p m v B U) (act : Γ ⊢[PRAAx] stable p F G m S a b B H) :
    Γ ⊢[PRAAx] TerminalLocalCompanion.rows p
      (TerminalLocalRemainder.iterate F G m (clock p a b v j) (j*S)) m := by
  have eq := TerminalIndexedIteration.iterate p F G m S a b v B H U j hp hm len hf base act
  have int := compose p B (walk H U m j) m hp ib (integral_walk p H U m j hp ih iu)
  have h := le_trans (le_succ_self one) hp.andE₁
  exact TerminalIndexedReadback.rows p F G m (clock p a b v j) (j*S) B (walk H U m j)
    (normalize_well_formed _ _ (pw_one_le h _)) (join eq (restrict (symm (lift_product B (walk H U m j) m)))) int

theorem digits (p F m G S v B H U : PTm n) (a : ZT n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (h : Γ ⊢[PRAAx] test p F m G S v B H U a) :
    Γ ⊢[PRAAx] TerminalIndexedPrice.digits p F m G S v a := by
  unfold test at h
  ipra_rcases h as ⟨ib,ih,iu,base,act⟩
  exact all_powers p (rows F m) (rows G m) m S a.pos a.neg v B H U (repetitions m v)
    hp hm (sequence_length _ _ _) (shaped F m) ib ih iu base act

#print axioms all_powers
#print axioms digits

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexedBasis
