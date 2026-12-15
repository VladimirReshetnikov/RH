import IPRADerivations.Algebra.DividedPowers.TranslatedLinearAction
import IPRADerivations.Algebra.DividedPowers.TranslatedMap
import IPRADerivations.Algebra.FiniteSeries.OrbitDescent
import IPRADerivations.Algebra.FiniteSeries.OrbitSeed
import IPRADerivations.Algebra.FiniteSeries.TwistDescent

/-! # Descend the coordinate selected by a lifted linear symmetry

Transport the linear combination through the coefficient map. When
the speed has order p²−1 in the residue algebra, averaging the lifted
orbit and applying the linear retraction gives the change of coordinate. -/

set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.Cleared

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.AnalyticNumberTheory
open Primes (prime)
open Coefficients
open ModularArithmetic (primePowerInverse subst_primePowerInverse)
open DividedPowers.OrdinaryRing

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def inertCoordinate (φ ψ : PTm 2) (p k D I d a J r s x y l m α g : PTm n) :=
  let q := pw p k
  let z := coeffLift p k J r s (linearSpeed q J r s l m α)
  let h := linearAction q J r s d (inst2 φ a x) l m g
  let G := rescaleIteration q J r s d h (pw q k)
  descendedOrbit ψ q D J r s y d z G I (primePowerInverse p k I)
omit [Coefficients] in
ipra_subst inertCoordinate [subst_descendedOrbit,subst_primePowerInverse,subst_rescaleIteration,
  subst_linearAction,subst_inst2,subst_coeffLift,subst_linearSpeed,pw]

variable [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]

theorem jet_map_linear_lift (φ : PTm 2) (p k D R S d a J r s x l m α g : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hD : Γ ⊢[PRAAx] le one D) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) D))
    (hJ : Γ ⊢[PRAAx] le one J) (hr : Γ ⊢[PRAAx] lt r (pw (pw p k) J))
    (hd : Γ ⊢[PRAAx] le one d) (hl : Γ ⊢[PRAAx] le one l) (hm : Γ ⊢[PRAAx] le one m)
    (hom : Γ ⊢[PRAAx] coeffHom φ (pw p k) D R S (pw p k) J r s x)
    (sym : let q := pw p k
      let Y := translatedCoordinate p k J r s d (inst2 φ a x)
      Γ ⊢[PRAAx] jetRescale q J r s (succ d) α Y ≐ evalJet q J r s d (succ d) Y g) :
    let q := pw p k
    let z := coeffLift p k J r s (linearSpeed q J r s l m α)
    let G := rescaleIteration q J r s d (linearAction q J r s d (inst2 φ a x) l m g) (pw q k)
    let Y := jetMap φ (succ d) x (translatedCoordinate p k D R S d a)
    Γ ⊢[PRAAx] jetRescale q J r s (succ d) z Y ≐ evalJet q J r s d (succ d) Y G := by
  have map := jet_map_translated_y φ p k D R S J r s x d a hq hD hR hJ hr hom
  have act := translated_linear_lift p k J r s d (inst2 φ a x) l m α g hp hq hJ hr hd hl hm sym
  exact (jet_rescale_congr _ _ _ _ _ (.eqRefl _) map).eqTrans
    (act.eqTrans (eval_jet_congr _ _ _ _ _ _ map.eqSymm (.eqRefl _)))

theorem inert_coordinate_change (φ ψ : PTm 2) (p k D I R S d a J r s x y l m α c W g : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le one k)
    (hD : Γ ⊢[PRAAx] le one D) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) D))
    (hd : Γ ⊢[PRAAx] le one d) (size : Γ ⊢[PRAAx] succ I ≐ p*p)
    (hc : Γ ⊢[PRAAx] neg (dvd p c))
    (hl : Γ ⊢[PRAAx] le one l) (hm : Γ ⊢[PRAAx] le one m)
    (data :
      let q := pw p k
      let Z := linearSpeed q J r s l m α
      let z := coeffLift p k J r s Z
      let Y := translatedCoordinate p k J r s d (inst2 φ a x)
      Γ ⊢[PRAAx] splitCoeffMap φ ψ q D R S J r s x y ⋏ coeffLinear φ ψ q D R S J r s x y ⋏
        inverseNormResidue p k J r s Z c W ⋏ primitiveResidue p k J r s z (pred (pw p two)) ⋏
        jetRescale q J r s (succ d) α Y ≐ evalJet q J r s d (succ d) Y g) :
    let q := pw p k
    let E := inertCoordinate φ ψ p k D I d a J r s x y l m α g
    Γ ⊢[PRAAx] jetVanish q D (succ d) E two ⋏ curveParameter p k D I R S d a ≐
      evalJet q D R S d (succ d) (translatedCoordinate p k D R S d a) (coordinateGenerator q D R S d E) := by
  intro q E
  have hq := le_trans hp.andE₁ (le_base_pw hk)
  ipra_rcases data as ⟨split,lin,norm,gen,sym⟩
  let Z := linearSpeed q J r s l m α
  unfold splitCoeffMap at split
  ipra_rcases split as ⟨hJ,hr,hom,ret,_⟩
  have sym' := jet_map_linear_lift φ p k D R S d a J r s x l m α g hp hq hD hR hJ hr hd hl hm hom sym
  have seed := square_orbit_seed p k J r s Z c W I hp hk hJ hr size hc norm gen
  have init := translated_coordinate_initial p k D R S d a hp hq hD hR hd
  have div := translated_coordinate_divisible p k D R S d a hp hq hD hR
  have fix := translated_coordinate_fixed p k D R S d a hq hD hR
  exact orbit_descent φ ψ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hq hJ hr hD hR hom ret lin
    hd seed.andE₁ seed.andE₂.andE₁ seed.andE₂.andE₂ init.andE₁ init.andE₂ div fix sym'

#print axioms jet_map_linear_lift
#print axioms inert_coordinate_change

end LeanProofs.IPRA.Algebra.DividedPowers.Cleared
