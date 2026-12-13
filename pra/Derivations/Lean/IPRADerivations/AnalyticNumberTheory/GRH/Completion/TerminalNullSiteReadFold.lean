import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSiteReadRealization
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SourceCoefficientReductionSemiFillingSplits

/-! Transport samples through variable-length products with a separate degree bound for each factor. -/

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
open private sum_prefix_le from
  IPRADerivations.AnalyticNumberTheory.GRH.Completion.SourceCoefficientReductionSemiFillingSplits

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem realize_fold (f g w : PTm 2) (p F S H z N x y t : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (room : Γ ⊢[PRAAx] lt (ap2 (sumF w) N t) F)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      realizes (Syn.shift p) (Syn.shift F) (Syn.shift H) (Syn.shift z) (inst2 w (var 0) (Syn.shift t))
        (inst2 f (var 0) (Syn.shift x)) (inst2 g (var 0) (Syn.shift y)))) :
    Γ ⊢[PRAAx] realizes p F H z (ap2 (sumF w) N t) (liftedProduct f p F S H N x) (qprod g N y) := by
  have hF := le_trans (Common.one_le_succ _) room
  ipra_induct_upto N using [subst_realizes,subst_liftedProduct,subst_qprod]
  · ipra_rw [sum_zero,ReplaySource.initial,product_zero] using [subst_realizes]
    exact realize_unit _ _ _ _ _ hp hF
  · ipra_step [ih,hi] with [hp,room] using [subst_realizes,subst_liftedProduct,subst_qprod,subst_prime]
    ipra_scope i sh Δ shifting [p,F,S,H,z,N,x,y,t]
    have fit := lt_of_le_of_lt (sum_prefix_le w (succ i) N' t' hi) room
    ipra_rw [sum_succ' w] at fit
    ipra_rw [sum_succ' w,ReplaySource.advance f,product_succ g] using [subst_realizes]
    exact realize_mul _ _ _ _ _ _ _ _ _ _ _ hp fit ih (h.allOpen.wk.wk.impE hi)

theorem constant_bound (N d : PTm n) :
    Γ ⊢[PRAAx] ap2 (sumF (var 1)) N d ≐ N*d := by
  ipra_induct_upto N
  · exact (sum_zero _ _).eqTrans (zero_mul _).eqSymm
  · ipra_step [ih,_hi]
    refine (sum_succ' _ _ _).eqTrans (Prf.eqTrans (congrAdd ih ?_) (succ_mul _ _).eqSymm)
    ipra_eval []

#print axioms realize_fold
#print axioms constant_bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SiteRead
