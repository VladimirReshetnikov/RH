import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLinearDegreeFactorial

/-! Split a product of digit powers of yᵢLᵢ(x) into the monomial on y
and the corresponding monomial on the transformed x variables. -/

set_option autoImplicit false
set_option maxHeartbeats 1380000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Probability.ProductPower (dg)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalFiniteProduct (qprod subst_qprod)
open GaussianRationalReciprocal (power subst_power)
open GaussianRationalPowerAlgebra (power_product)
open MonomialValue (monomial digitBody digit_at paired_product)
open TerminalFillingTraceLabelCounts (degreeCounts subst_degreeCounts)
open TerminalJetDivisibility (multiFact)
open private degree_counts_at from
  IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Filling.TerminalFillingTraceLabelCounts

variable {n : ℕ} {Γ : List (Fm PTm n)}

def powerVariable (data b e i : PTm n) := power (inst2 pairingBody i data) (dg b i e)
ipra_subst powerVariable [subst_power,subst_inst2,dg,pw,subst_ap2]

def pairedPower : PTm 2 :=
  let data := fstT (var 1)
  let e := sndT (var 1)
  powerVariable data (fstT e) (sndT e) (var 0)

def pairedPowerData (M m x y b e : PTm n) := pairT (bilinearData M m x y) (pairT b e)
ipra_subst pairedPowerData

theorem paired_power_at (M m x y b e i : PTm n) :
    Γ ⊢[PRAAx] inst2 pairedPower i (pairedPowerData M m x y b e) ≐
      power (inst2 pairingBody i (bilinearData M m x y)) (dg b i e) := by
  change Γ ⊢[PRAAx] _ ≐ powerVariable (bilinearData M m x y) b e i
  ipra_eval [pairedPower,pairedPowerData,subst_powerVariable]

theorem paired_power_entry (M m N x y b e i : PTm n) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] inst2 pairedPower i (pairedPowerData M m x y b e) ≐
      qmul (inst2 MonomialValue.digitBody i (pairT y (pairT b e)))
        (inst2 MonomialValue.digitBody i (pairT (linearApply M x m N) (pairT b e))) := by
  refine (paired_power_at _ _ _ _ _ _ _).eqTrans ?_
  refine Prf.eqTrans ?_ (qmul_congr (digit_at _ _ _ _) (digit_at _ _ _ _)).eqSymm
  have eq := (pairing_body_at (Γ := Γ) M m x y i).eqTrans
    (qmul_congr (.eqRefl _) (linear_apply_at _ _ _ _ _ hi).eqSymm)
  exact (congrAp2 GaussianRationalReciprocal.powerF (.eqRefl _) eq).eqTrans (power_product _ _ _)

theorem paired_power_product (M m N x y b e : PTm n) :
    Γ ⊢[PRAAx] qprod pairedPower N (pairedPowerData M m x y b e) ≐
      qmul (monomial y b N e) (monomial (linearApply M x m N) b N e) := by
  refine paired_product _ _ _ _ _ _ _ ?_
  ipra_enter [hi] using [subst_pairedPowerData,subst_pairT,subst_linearApply]
  exact paired_power_entry _ _ _ _ _ _ _ _ hi

#print axioms paired_power_at
#print axioms paired_power_entry
#print axioms paired_power_product

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst
