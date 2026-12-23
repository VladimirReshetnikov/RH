import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaInertDerivativeLog
import IPRADerivations.Algebra.DividedPowers.MonicRoot
import IPRADerivations.Algebra.FiniteSeries.QuadraticSeeds
import IPRADerivations.Algebra.FiniteSeries.TranslatedEmbedding

/-! # Computing the inert logarithm from one symmetry and one derivative

Use the corrected root α in the translated extension. The symmetry
acts on the curve coordinate at α. The two digits of the primitive
residue then determine the coefficient of the projected logarithm. -/

set_option autoImplicit false
set_option maxHeartbeats 2900000
set_option maxRecDepth 15500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra.PolynomialWords (noRoot noRoot_not_dvd)
open LeanProofs.IPRA.Algebra.DividedPowers
open TableRing (monicRoot subst_monicRoot monic_root)
open Primes (prime)
open HeckeColengthResidueSums (scalarVector)
open ModularArithmetic (primePowerInverse)
open TerminalJetExponential (inertDegree subst_inertDegree)
open MonicCoefficients (translatedRelation subst_translatedRelation translatedData subst_translatedData
  translationEmbeddingData subst_translationEmbeddingData translation_split_linear evenRetraction)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def inertSymmetryCoefficient (p d S a u δ t g : PTm n) :=
  let k := d+d
  let q := pw p k
  let D := inertDegree p
  let R := weightedRoot q p u
  let r := translatedRelation q p D u δ
  let x := translationEmbeddingData q p D t u δ
  let y := translatedData q D R S δ
  let G := WordField.maximal p two (rem δ p)
  let α := monicRoot p k D t u δ
  let E := inertCoordinate packedEvalBody evenRetraction p k D D d a (two*D) r t x y
    (rem G p) (coef p G one) α g
  inertLogCoefficient p d R S (actionScalar q D R S u) a E

ipra_subst inertSymmetryCoefficient [pw,subst_inertDegree,subst_weightedRoot,subst_translatedRelation,
  subst_translationEmbeddingData,subst_translatedData,WordField.subst_maximal,subst_monicRoot,
  subst_inertCoordinate,subst_coef,subst_inertLogCoefficient,subst_actionScalar]

theorem inert_log_of_symmetry (p d S a b h δ t g : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hd : Γ ⊢[PRAAx] le one d)
    (odd : Γ ⊢[PRAAx] rem p two ≐ one) (hb : Γ ⊢[PRAAx] neg (dvd p b))
    (miss : Γ ⊢[PRAAx] noRoot p δ) :
    let k := d+d
    let q := pw p k
    let D := inertDegree p
    let u := pred q * primePowerInverse p k b
    let R := weightedRoot q p u
    let J := two*D
    let r := translatedRelation q p D u δ
    let x := translationEmbeddingData q p D t u δ
    let α := monicRoot p k D t u δ
    let Y := translatedCoordinate p k J r t d (inst2 packedEvalBody a x)
    let L := actionScalar q D R S
    let V := scalarVector q D (pred q) (L b)
    (Γ ⊢[PRAAx] jetRescale q J r t (succ d) α Y ≐ evalJet q J r t d (succ d) Y g) →
    (Γ ⊢[PRAAx] le (p*p) d ⟶ primeSquareResidue p k D (inertDerivative p k D R S a) (L b)) →
    (Γ ⊢[PRAAx] parameterPacket q p D D R S (L u) V ⋏ curveDilation p d D D R S V a ⋏
      inertLogResult p d R S V a h (inertSymmetryCoefficient p d S a u δ t g)) := by
  intro k q D u R J r x α Y L V sym deriv
  let y := translatedData q D R S δ
  let G := WordField.maximal p two (rem δ p)
  let l := rem G p
  let m := coef p G one
  let c := primePowerInverse p one (mixedNorm δ l m)
  let Z := mixedSpeed q J r t l m α
  have hk := le_trans hd (le_add_right d d)
  have hq := le_trans hp.andE₁ (le_base_pw hk)
  have hD := ExponentialScales.inert_degree p hp.andE₁
  have maps := translation_split_linear q p D S u δ t hq hD
  have root := monic_root p k D t u δ hp hk (le_trans Common.one_le_two hD) odd
    (noRoot_not_dvd (le_trans Common.one_le_two hp.andE₁) miss)
  have seeds := quadratic_seeds hp hk maps.andE₁.andE₁ maps.andE₁.andE₂.andE₁ miss root.andE₁ root.andE₂
  ipra_rcases seeds as ⟨hl,hm,hc,_,norm,gen⟩
  exact inert_derivative_log packedEvalBody evenRetraction p d S a b J r t x y l m α c
    (inverseNormError p k J r t Z c) g h hp hd odd hb hc hl hm
    (.andI maps.andE₁ (.andI maps.andE₂ (.andI norm (.andI gen (.andI sym deriv)))))

#print axioms subst_inertSymmetryCoefficient
#print axioms inert_log_of_symmetry

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
