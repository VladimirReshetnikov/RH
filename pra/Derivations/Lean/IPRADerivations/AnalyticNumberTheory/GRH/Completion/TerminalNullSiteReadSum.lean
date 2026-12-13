import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSiteReadRealization
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSparseShift
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullProjectionWeights

/-! Recover a Gaussian sum from an ordinary evaluation of the residue vector sum. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SiteRead

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthResidueSums (weightedVector subst_weightedVector weighted_vector_at
  weightedCoordinate coordinateBody coordinate_body_at)
open HeckeColengthResidueUnitSearch (coordinateVector coordinate_vector_at subst_coordinateVector)
open TerminalJetResidueProducts (rem_sum_factor)
open Primes (prime)
open Fermat (subst_prime)
open LeanProofs.IPRA.Signum (sg)
open Totatives (sg_lt sg_le)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalFiniteProduct (qprod product_zero product_succ subst_qprod)
open GaussianRationalFiniteSum (sum subst_sum)
open RationalGaussianRealPart (embedBody)
open GaussianRationalSyntheticBounds (natCode)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def lowTerms (f : PTm 2) (F N x d : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    low (Syn.shift F) (inst2 f (var 0) (Syn.shift x)) (Syn.shift d))
ipra_subst lowTerms [Syn.subst_shift,Syn.shift_subst,subst_low]

theorem low_at (f : PTm 2) (F N x d i : PTm n) (h : Γ ⊢[PRAAx] lowTerms f F N x d)
    (hi : Γ ⊢[PRAAx] lt i N) : Γ ⊢[PRAAx] low F (inst2 f i x) d := by
  ipra_elim h at i with [hi] using [lowTerms,subst_low]

theorem low_weighted (w f : PTm 2) (q F N x d : PTm n)
    (h : Γ ⊢[PRAAx] lowTerms f F N x d) :
    Γ ⊢[PRAAx] low F (weightedVector w f q F N x) d := by
  refine degree _ _ _ ?_
  ipra_enter [hl,hd] with [h] using [subst_weightedVector,subst_lowTerms]
  refine weighted_miss _ _ _ _ _ _ _ hl ?_
  ipra_enter [hi] with [h,hl,hd] using [subst_lowTerms,subst_entry]
  exact off _ _ _ _ (low_at _ _ _ _ _ _ h hi) hl hd

theorem realize_sum (w f g : PTm 2) (p F H z N x y d : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      low (Syn.shift F) (inst2 f (var 0) (Syn.shift x)) (Syn.shift d) ⋏
      qAgrees (Syn.shift p) (succ (Syn.shift H))
        (visibleNat (inst2 w (var 0) (Syn.shift x) *
          value (Syn.shift F) (inst2 f (var 0) (Syn.shift x)) (Syn.shift z)))
        (inst2 g (var 0) (Syn.shift y)))) :
    Γ ⊢[PRAAx] realizes p F H z d (weightedVector w f (pw p (succ H)) F N x) (sum g N y) := by
  refine .andI (low_weighted _ _ _ _ _ _ _ ?_) ?_
  · unfold lowTerms
    ipra_enter [hi] using [subst_low]
    exact (h.allOpen.wk.impE hi).andE₁
  · have read := value_weighted w f _ F N x z (pw_one_le (le_trans Common.one_le_two hp.andE₁) (succ H))
    refine q_agree_trans hp (visible_of_rem _ _ _ _ hp read) ?_
    refine q_agree_congr (visible_sum _ _ _).eqSymm (.eqRefl _) (q_agree_sum _ _ _ _ _ _ _ hp ?_)
    ipra_enter [hi] using [subst_pairT]
    rw [visible_body_at]
    exact q_agree_congr (visible_congr (term_at _ _ _ _ _ _).eqSymm) (.eqRefl _)
      (h.allOpen.wk.impE hi).andE₂

#print axioms low_at
#print axioms low_weighted
#print axioms realize_sum

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SiteRead
