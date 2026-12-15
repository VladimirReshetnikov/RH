import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingOuterTerm
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingSubstitution
import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.IntegralReduction

/-! Collect all monomials of a homogeneous prefactor. The same output power clears their sum and the reduced product coefficient. -/

set_option autoImplicit false
set_option maxHeartbeats 2700000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Analysis
open RationalPrimeDivisibility (integral_natural_sum integral_after_reduction)
open Primes (prime)
open Fermat (subst_prime)
open RationalArithmetic (multiply subst_multiply)
open GaussianRationalSyntheticBounds (natCode subst_natCode natCode_congr natCode_add)
open RationalAlgebra (multiply_add multiply_congr)
open RationalDeterminantPrimeIntegral (integral subst_integral integral_add)
open private integral_congr from
  IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalDeterminantPrimeIntegral
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open TerminalFillingTraceLabelCounts (degreeCounts subst_degreeCounts)
open TerminalFillingKronecker (labelRange subst_labelRange totalDegree substitutedExponent)
open TerminalJetExponential (scales)
open ReplayLinear (needed transposeInput tariffsAt)
open RationalAlgebra (multiply_associative)
open MinorSubst (volume subst_volume degreeWord)
open LiftDual (subst_flipMatrix)
open GaussianRationalFiberVandermonde (subst_table)
open SiteRead (unitInput)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem outer_sum_integral (a : FamilyNetwork n) (H b D I C d A J L k c P l j : PTm n)
    (hp : Γ ⊢[PRAAx] prime a.p) (hl : Γ ⊢[PRAAx] lt l a.degree)
    (hW : Γ ⊢[PRAAx] le one (a.Q*b*pw (succ d) (slotCount a.Q b)))
    (ha : Γ ⊢[PRAAx] labelRange A L a.r)
    (hc : Γ ⊢[PRAAx] integral a.p c)
    (high : Γ ⊢[PRAAx] le d (succ H))
    (hI : Γ ⊢[PRAAx] le I D) (sc : Γ ⊢[PRAAx] scales a.p D I C)
    (hb : Γ ⊢[PRAAx] le b a.N)
    (perm : Γ ⊢[PRAAx] a.permutation) (lim : Γ ⊢[PRAAx] a.limited)
    (room : Γ ⊢[PRAAx] le (couplingTotal a.p (chosenExponents a.edges A L) J L + k) d)
    (hom : Γ ⊢[PRAAx] homogeneous d (slotCount a.Q b) P k) :
    Γ ⊢[PRAAx] integral a.p (multiply (natCode (pw a.p (needed a b D I d j)))
      (multiply (unitScale a.p D d L c)
        (natCode (ap2 (sumF outerBody) (count P) (outerData a.p a.degree a.S H P (networkBlocks a H b d A J L) j l))))) := by
  refine integral_congr _ (multiply_associative _ _ _).eqSymm ?_
  refine integral_natural_sum _ _ _ _ _ hp ?_
  ipra_enter [hi] with [hp,hl,hW,ha,hc,high,hI,sc,hb,perm,lim,room,hom] using
    [subst_prime,subst_network_degree,subst_labelRange,subst_integral,TerminalJetExponential.subst_scales,
     FamilyNetwork.permutation,subst_routes,FamilyNetwork.limited,subst_boundedEdges,
     subst_couplingTotal,subst_chosenExponents,subst_homogeneous,subst_slotCount,subst_count,
     subst_multiply,subst_natCode,subst_needed,subst_unitScale,subst_outerData,subst_networkBlocks,pw]
  ipra_scope i sh Δ shifting [H,b,D,I,C,d,A,J,L,k,c,P,l,j]
  exact outer_term_integral (ReplayLinear.extend a) H' b' D' I' C' d' A' J' L' k' c' P' l' j' i
    hp hl hW ha hc high hI sc hb perm lim room hom hi

theorem homogeneous_prefactor_integral (a : FamilyNetwork n) (H b D I C d A J L k c P l j : PTm n)
    (hp : Γ ⊢[PRAAx] prime a.p) (hl : Γ ⊢[PRAAx] lt l a.degree)
    (hW : Γ ⊢[PRAAx] le one (a.Q*b*pw (succ d) (slotCount a.Q b)))
    (ha : Γ ⊢[PRAAx] labelRange A L a.r)
    (hc : Γ ⊢[PRAAx] integral a.p c)
    (high : Γ ⊢[PRAAx] le d (succ H))
    (hI : Γ ⊢[PRAAx] le I D) (sc : Γ ⊢[PRAAx] scales a.p D I C)
    (hb : Γ ⊢[PRAAx] le b a.N)
    (perm : Γ ⊢[PRAAx] a.permutation) (lim : Γ ⊢[PRAAx] a.limited)
    (room : Γ ⊢[PRAAx] le (couplingTotal a.p (chosenExponents a.edges A L) J L + k) d)
    (hom : Γ ⊢[PRAAx] homogeneous d (slotCount a.Q b) P k) :
    let Q := networkBlocks a H b d A J L
    let T := product a.p a.degree a.S H Q P
    let x := entry (coeff (pw a.p (succ H)) a.degree T j) l
    Γ ⊢[PRAAx] integral a.p (multiply (natCode (pw a.p (needed a b D I d j)))
      (multiply (unitScale a.p D d L c) (natCode x))) := by
  intro Q T x
  have dbl := coupling_length_double a.p d (chosenExponents a.edges A L) J L hp
    (le_trans (le_add_right _ _) room)
  have loss := le_trans (scale_loss_degree a.p D d L hp sc.andE₁ dbl) high
  exact integral_after_reduction a.p (succ H) (scaleLoss a.p D d L) _ _ x _ hp
    (unit_scale_net _ _ _ _ _ hp hc) loss (outer_coefficient _ _ _ _ P Q j l hp hl)
    (outer_sum_integral a H b D I C d A J L k c P l j hp hl hW ha hc high hI sc hb perm lim room hom)

#print axioms outer_sum_integral
#print axioms homogeneous_prefactor_integral

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
