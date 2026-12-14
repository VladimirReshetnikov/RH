import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingOuterCoefficient
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingUniformDegree
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingCoefficient
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLiftDualMoveComponent

/-! Use homogeneity to read the exponent of each prefactor term as a valid output word of its original degree. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Analysis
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

theorem outer_term_integral (a : FamilyNetwork n) (H b D I C d A J L k c P l j i : PTm n)
    (hp : Γ ⊢[PRAAx] prime a.p) (hl : Γ ⊢[PRAAx] lt l a.degree)
    (hW : Γ ⊢[PRAAx] le one (a.Q*b*pw (succ d) (slotCount a.Q b)))
    (ha : Γ ⊢[PRAAx] labelRange A L a.r)
    (hc : Γ ⊢[PRAAx] integral a.p c)
    (high : Γ ⊢[PRAAx] le d (succ H))
    (hI : Γ ⊢[PRAAx] le I D) (sc : Γ ⊢[PRAAx] scales a.p D I C)
    (hb : Γ ⊢[PRAAx] le b a.N)
    (perm : Γ ⊢[PRAAx] a.permutation) (lim : Γ ⊢[PRAAx] a.limited)
    (room : Γ ⊢[PRAAx] le (couplingTotal a.p (chosenExponents a.edges A L) J L + k) d)
    (hom : Γ ⊢[PRAAx] homogeneous d (slotCount a.Q b) P k)
    (hi : Γ ⊢[PRAAx] lt i (count P)) :
    Γ ⊢[PRAAx] integral a.p (multiply
      (multiply (natCode (pw a.p (needed a b D I d j))) (unitScale a.p D d L c))
      (natCode (inst2 outerBody i (outerData a.p a.degree a.S H P (networkBlocks a H b d A J L) j l)))) := by
  let R := degreeCounts (succ d) (exponent P i) (slotCount a.Q b)
  have w := word_at _ _ _ _ _ hom hi
  have hd : Γ ⊢[PRAAx] le (networkDegree a b A J L R) d :=
    le_congr (congrAdd (.eqRefl _) w.andE₂.eqSymm) (.eqRefl _) room
  have loss := le_trans (network_loss_degree a b D d A J L R hp sc.andE₁ hd) high
  have h := network_coefficient_integral a H b D I C d A J L R c (vector P i) l j
    hp hl hW ha hc loss hI sc hb perm lim hd
  refine integral_congr _ ((multiply_associative _ _ _).eqTrans
    (multiply_congr (.eqRefl _) (multiply_congr (.eqRefl _) (natCode_congr ?_)))) h
  refine (outer_body_at _ _ _ _ _ _ _ _ _).eqTrans ?_
  unfold outerEntry networkPolynomial
  ipra_rw [w.andE₁] using [subst_entry,subst_coeff,subst_attach]

#print axioms outer_term_integral

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
