import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesSampleCell

/-! A live index reads its own ratio from the original gamma table.
The exact routed equality also holds at zero cells. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7300

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open RationalArithmetic (multiply subst_multiply select_zero select_one)
open RationalAlgebra (multiply_congr)
open RationalGaussianEmbedding (scalarZero subst_scalarZero)
open TerminalJetExponential (multiply_zero_left multiply_zero_right)
open RationalGaussianEmbedding (scalarOne)
open TerminalFillingKronecker (totalDegree)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open RationalScalarDeterminantGaussianEmbedding (product_zero)
open Primes (prime)
open TerminalJetExponential (coefficients)
variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem routed_ratio_term (p V D I W N A J B m R k r i t Y v : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hV : Γ ⊢[PRAAx] le one V) (hD : Γ ⊢[PRAAx] le one D)
    (ha : Γ ⊢[PRAAx] xiIntegralInputs p N A B m)
    (hw : Γ ⊢[PRAAx] coefficients p W (succ N)) (hk : Γ ⊢[PRAAx] lt k R)
    (hv : Γ ⊢[PRAAx] v ≐ routedPack p V D I W N A J B m R k r i t Y)
    (hf : Γ ⊢[PRAAx] neg (xiCell p D I W N A J B m R k r i t ≐ scalarZero) ⟶
      cellRatios p V D I N A J B m R k i t Y) :
    Γ ⊢[PRAAx] xiCell p D I W N A J B m R k r i t ≐ powerTerm p V D v := by
  ipra_cases (eq_or_ne (xiCell p D I W N A J B m R k r i t) scalarZero) as [z,nz]
    with [hp,hV,hD,ha,hw,hk,hv,hf]
  · have e := hv.eqTrans (select_one _ _ _ (eqb_of_eq z))
    ipra_rw [e] using [subst_powerTerm]
    exact z.eqTrans (empty_pack_term _ _ _).eqSymm
  have e := hv.eqTrans (select_zero _ _ _ (eqb_of_ne nz))
  ipra_rw [e] using [subst_powerTerm]
  exact ratio_live_term _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hV hD ha hw hk nz (hf.impE nz)

def slotRatio (p V D I N A J B m R k i t Y j : PTm n) :=
  ratioFactor p V D I (entry (fstT (fstT Y)) j) (entry (sndT (fstT Y)) j)
    (entry (fstT (sndT Y)) j) (entry (sndT (sndT Y)) j)
    (inst3 lastRows j (spotChoice p N J m R i t j) (cellWalk p N A J B m R k i t))
ipra_subst slotRatio

def inputRatio (p V D I A G Z C U a z : PTm n) :=
  ratioFactor p V D I (tableItem G a z) (tableItem Z a z)
    (tableItem C a z) (tableItem U a z) (tableItem A a z)
ipra_subst inputRatio

theorem ratio_from_input (p V D I N A J B m R k i t G Z C U Y a z j : PTm n)
    (h : Γ ⊢[PRAAx] tableReads Y G Z C U a z j)
    (eq : Γ ⊢[PRAAx] inst3 lastRows j (spotChoice p N J m R i t j) (cellWalk p N A J B m R k i t) ≐
      entry (entry A a) z)
    (hx : Γ ⊢[PRAAx] inputRatio p V D I A G Z C U a z) :
    Γ ⊢[PRAAx] slotRatio p V D I N A J B m R k i t Y j := by
  unfold slotRatio
  ipra_rw [h.andE₁,h.andE₂.andE₁,h.andE₂.andE₂.andE₁,h.andE₂.andE₂.andE₂,eq] using [subst_ratioFactor]
  exact hx

#print axioms routed_ratio_term
#print axioms ratio_from_input

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
