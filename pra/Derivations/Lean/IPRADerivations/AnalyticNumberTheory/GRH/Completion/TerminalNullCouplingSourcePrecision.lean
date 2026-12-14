import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingSourceProduct

/-! To replace the natural coefficient by a source contraction it suffices to match their residues modulo the prime to the degree. -/

set_option autoImplicit false
set_option maxHeartbeats 1450000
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

theorem natural_agreement {p k x y : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (e : Γ ⊢[PRAAx] rem x (pw p k) ≐ rem y (pw p k)) :
    Γ ⊢[PRAAx] agreesAt p k (natCode x) (natCode y) :=
  agree_chain hp (VectorJet.reverse_agreement hp (agree_remainder _ _ _ hp))
    (agree_congr (natCode_congr e.eqSymm) (.eqRefl _) (agree_remainder _ _ _ hp))

theorem source_residue_integral (a : FamilyNetwork n) (H b D I C d A J L k c r l j x : PTm n)
    (hp : Γ ⊢[PRAAx] prime a.p) (hl : Γ ⊢[PRAAx] lt l a.degree)
    (hW : Γ ⊢[PRAAx] le one (a.Q*b*pw (succ d) (slotCount a.Q b)))
    (ha : Γ ⊢[PRAAx] labelRange A L a.r)
    (hc : Γ ⊢[PRAAx] integral a.p c)
    (high : Γ ⊢[PRAAx] le d (succ H))
    (hI : Γ ⊢[PRAAx] le I D) (sc : Γ ⊢[PRAAx] scales a.p D I C)
    (hb : Γ ⊢[PRAAx] le b a.N)
    (perm : Γ ⊢[PRAAx] a.permutation) (lim : Γ ⊢[PRAAx] a.limited)
    (room : Γ ⊢[PRAAx] le (couplingTotal a.p (chosenExponents a.edges A L) J L + k) d)
    (w : Γ ⊢[PRAAx] degreeWord d (volume a.Q b a.m) r k)
    (e : Γ ⊢[PRAAx] rem x (pw a.p d) ≐ rem (sourceCoordinate a H b d A J L r l j) (pw a.p d)) :
    Γ ⊢[PRAAx] integral a.p (multiply (natCode (pw a.p (needed a b D I d j)))
      (multiply (unitScale a.p D d L c) (natCode x))) := by
  have dbl := coupling_length_double a.p d (chosenExponents a.edges A L) J L hp
    (le_trans (le_add_right _ _) room)
  have loss := scale_loss_degree a.p D d L hp sc.andE₁ dbl
  have eq := SpreadCodedPAdicIntegrality.sDivisible_mono hp
    (le_congr (zero_add _).eqSymm (.eqRefl _) loss) (natural_agreement hp e)
  have comp := coupling_precision a.p zero _ _ _ _ hp (unit_scale_net a.p D d L c hp hc) eq
  exact integral_of_agreement hp (VectorJet.nat_integral _ _ hp) comp
    (source_coordinate_integral a H b D I C d A J L k c r l j hp hl hW ha hc high hI sc hb perm lim room w)

#print axioms natural_agreement
#print axioms source_residue_integral

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
