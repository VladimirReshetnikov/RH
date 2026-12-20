import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.CharacterSamples.RawCharacterWeightedPhaseAgreement
import IPRADerivations.Core.RewriteTactics
import IPRADerivations.Core.SumOrder

/-! # The natural sum of observation costs for a weighted phase row -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.MellinBridgeSum

open_ipra
open LeanProofs.IPRA.Analysis
open RawCharacterNamedRationalPower (weightCoordinate weightData)
open RawCharacterWeightedPhaseAgreement (rowCost)

variable {n : ℕ} {Γ : List (Fm PTm n)}

ipra_subst weightCoordinate [GaussianDominantPairAlgebra.subst_radiusPoint]
ipra_subst weightData [subst_weightCoordinate,
  RawCharacterNamedAnchorExponential.subst_data]
ipra_subst rowCost [subst_weightData,ComplexPhase.subst_data]

/-- The packed point `(a, b, u, v, den)`. -/
def costData (a b u v den : PTm n) : PTm n := pairT (pairT a b) (pairT (pairT u v) den)

/-- The modulus `rowCost (i+1) a b u v den` of the weighted phase at the integer `i+1`. -/
def costBody : PTm 2 :=
  let y := var 1
  rowCost (succ (var 0)) (fstT (fstT y)) (sndT (fstT y)) (fstT (fstT (sndT y))) (sndT (fstT (sndT y)))
    (sndT (sndT y))

/-- The natural sum of the moduli of the rows `1 ≤ t ≤ T`. -/
def costSum (T a b u v den : PTm n) : PTm n := ap2 (sumF costBody) T (costData a b u v den)

set_option maxHeartbeats 1600000 in
theorem cost_body_at (a b u v den j : PTm n) :
    Γ ⊢[PRAAx] inst2 costBody j (costData a b u v den) ≐ rowCost (succ j) a b u v den := by
  simp only [inst2, costBody, costData, subst_rowCost, subst_fstT, subst_sndT, Syn.subst_var, PTm.subst_succ,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  ipra_rw! [fst_pair (pairT a b) (pairT (pairT u v) den), snd_pair (pairT a b) (pairT (pairT u v) den),
    fst_pair a b, snd_pair a b, fst_pair (pairT u v) den, snd_pair (pairT u v) den,
    fst_pair u v, snd_pair u v]

theorem row_cost_le (T a b u v den j : PTm n) (hj : Γ ⊢[PRAAx] lt j T) :
    Γ ⊢[PRAAx] le (rowCost (succ j) a b u v den) (costSum T a b u v den) :=
  le_congr (cost_body_at a b u v den j) (.eqRefl _) (sum_term_le costBody hj)

#print axioms cost_body_at
#print axioms row_cost_le

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.MellinBridgeSum
