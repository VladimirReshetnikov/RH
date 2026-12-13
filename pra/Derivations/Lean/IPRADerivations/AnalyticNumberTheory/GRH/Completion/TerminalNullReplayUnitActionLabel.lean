import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplayUnitValue
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorSitePrefix

/-! Normalize each direction label before evaluating the replay sum.
The site weight in the exponent is absorbed into the scalar argument. -/

set_option autoImplicit false
set_option maxHeartbeats 970000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SiteRead

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthResidueUnitSearch (coordinateVector subst_coordinateVector coordinate_vector_at)
open HeckeColengthResidueSums (scalarVector subst_scalarVector scalar_vector_at scalar_vector_coordinates)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open MinorSubst (address subst_address address_lt volume subst_volume)
open Primes (prime)
open Fermat (subst_prime)
open ReplayLinear (unitDirections unitValues labelsBounded unitData subst_unitData unitBody unitSum unit_body_at)
open MinorSubst (powerSites subst_powerSites)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalSyntheticDivision (qmul_congr)
open TerminalFillingPolynomialMinor (exponentAt subst_exponentAt scalarTable subst_scalarTable scalar_at)
open MinorSite (siteValues subst_siteValues site_values_at)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalMatrixFiniteSums (scalarDot subst_scalarDot scalarData subst_scalarData
  scalarBody scalar_body_at scalar_dot_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def labelData (W E r k : PTm n) := pairT (pairT W E) (pairT r k)
ipra_subst labelData

def labelBody : PTm 2 :=
  let u := fstT (var 1)
  let v := sndT (var 1)
  fstT u * exponentAt (sndT u) (fstT v) (var 0) (sndT v)

theorem label_body_at (W E r k a : PTm n) :
    Γ ⊢[PRAAx] inst2 labelBody a (labelData W E r k) ≐ W * exponentAt E r a k := by
  ipra_eval [labelBody,labelData,subst_exponentAt]

theorem label_power (W E r k m t a : PTm n)
    (ha : Γ ⊢[PRAAx] lt a m) (hk : Γ ⊢[PRAAx] lt k m) :
    Γ ⊢[PRAAx] visibleNat (pw t (inst2 labelBody a (labelData W E r k))) ≐
      cell (scalarTable E r m (visibleNat (pw t W))) a k := by
  refine Prf.eqTrans ?_ (scalar_at E r m _ a k ha hk).eqSymm
  refine Prf.eqTrans ?_ (SourceEvaluation.natural_power (pw t W) (exponentAt E r a k)).eqSymm
  exact visible_congr ((congrAp2 powF (label_body_at W E r k a) (.eqRefl t)).eqTrans
    (pw_pow t W (exponentAt E r a k)).eqSymm)

theorem power_dot (W E r k m t A i : PTm n) (hk : Γ ⊢[PRAAx] lt k m) :
    Γ ⊢[PRAAx] powerSum labelBody m (labelData W E r k) t A i ≐
      scalarDot A (scalarTable E r m (visibleNat (pw t W))) m i k := by
  refine GaussianRationalFiniteSum.sum_congr_bounded (powerBody labelBody) scalarBody m
    (unitData (labelData W E r k) t A i)
    (scalarData A (scalarTable E r m (visibleNat (pw t W))) i k) ?_
  ipra_enter [ha] with [hk] using [subst_unitData,subst_labelData,subst_scalarData,
    subst_scalarTable,subst_visibleNat]
  refine (power_body_at labelBody _ _ _ _ _).eqTrans ?_
  refine (qmul_commutative _ _).eqTrans (Prf.eqTrans ?_ (scalar_body_at _ _ _ _ _).eqSymm)
  exact qmul_congr (.eqRefl _) (label_power _ _ _ _ _ _ _ ha hk)

theorem power_site (W E r k m t A i Q s : PTm n)
    (hk : Γ ⊢[PRAAx] lt k m) (hs : Γ ⊢[PRAAx] lt s Q) :
    Γ ⊢[PRAAx] powerSum labelBody m (labelData W (entry E s) r k) t A i ≐
      scalarDot A (entry (siteValues E r m Q (visibleNat (pw t W))) s) m i k :=
  (power_dot _ _ _ _ _ _ _ _ hk).eqTrans
    (scalar_dot_congr (.eqRefl _) (site_values_at _ _ _ _ _ _ hs).eqSymm
      (.eqRefl _) (.eqRefl _) (.eqRefl _))

#print axioms label_body_at
#print axioms label_power
#print axioms power_dot
#print axioms power_site

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SiteRead
