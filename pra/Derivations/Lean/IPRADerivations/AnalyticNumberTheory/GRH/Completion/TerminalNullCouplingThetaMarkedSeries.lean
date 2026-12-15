import IPRADerivations.Algebra.DividedPowers.WeightedMarkedTheta
import IPRADerivations.Algebra.DividedPowers.OrdinaryMarkedSquare
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaTranslatedThetaAddition
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaClearedCurve
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaKernelScalar
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaGaussianRows
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaQuadraticPower
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaEvaluateQuadratic
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaUnivariateCurve

/-! # Comparing the two marked curves after clearing at p

The weight map supplies the common argument pz. The required
Gaussian difference contributes p u to the quadratic parameter,
where 2u = −t. The proof uses the same degree and modulus on
both sides, even after an additional nonunit rescaling. -/

set_option autoImplicit false
set_option maxHeartbeats 1950000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra.DividedPowers
open LeanProofs.IPRA.Foundations.MasterCertificate (sequence)
open TableRing OrdinaryRing
open Primes (prime)
open Coefficients

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem marked_split_series (p k F R S d a A t r u h H : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (change :
      let c : TableContext Γ := ⟨pw p k,F,R,S,d,hq,hF,hR⟩
      Marked.Change (constantTable c a) (constantTable c A) (constantTable c t) (constantTable c r))
    (half : let q := pw p k
      Γ ⊢[PRAAx] coeffScale q F (pred q) t ≐ coeffScale q F two u)
    (balance : let q := pw p k
      Γ ⊢[PRAAx] h ≐ coeffAdd q F (coeffScale q F p u)
        (coeffMul q F R S (coeffPower q F R S r two) H)) :
    let q := pw p k
    let b : TableContext Γ := ⟨q,F,R,S,succ d,hq,hF,hR⟩
    let j := ofJet b
    let T := splitSeries p k F R S d
    j (jetRescale q F R S (succ d) r (T A H))^2 =
      j (T a h)^2 * (1 + constant b t * j (translatedX p k F R S d a)) := by
  intro q b j T
  let c : TableContext Γ := ⟨q,F,R,S,d,hq,hF,hR⟩
  let z := coeffZero q F
  let M := succ d
  let Z := jetRescale q F R S M r
  let Q := quadraticSeries p k F R S d
  let L i := curveHistory q F R S i z d
  let Y i := sequence readT M (clearedCurve p k F R S i z d)
  let g := coeffScale q F p u
  let G := derivativeMap p k F M (gaussian q F R S M t)
  have eq : j (Z (Y A)) ^ 2 = (j (Y a) * j G)^2 *
      (1 + constant b t * j (translatedX p k F R S d a)) := by
    have old := of_jet_congr b (jet_rescale_congr q F R S M (.eqRefl r)
      (derivative_map_T p k F d (L A)).eqSymm)
    have new := of_jet_congr b (derivative_map_T p k F d (L a)).eqSymm
    have x := of_jet_congr b (derivative_map_X p k F d (L a)).eqSymm
    unfold j Y Z translatedX clearedCurve
    unfold L z at old new x
    rw [old,new,x]
    exact weighted_marked_theta c derivativeFactor (pairT p k) a A t r
      (derivative_factor_initial _ _ hp hq) (fun U V => derivative_map_mul p k F R S M U V hp hF) change
  refine correct_marked_square b r (Y A) (Y a) (Q H) (Q h) G _ eq ?_
  change j (Q h) = j (jetMul q F R S M G (Z (Q H)))
  apply of_jet_congr
  have hG := gaussian_quadratic p k F R S d t u hp hq hF hR half
  have hZ := quadratic_rescale p k F R S d r H hq hF hR
  refine Prf.eqTrans ?_ (jet_mul_congr _ _ _ _ _ hG hZ).eqSymm
  unfold Q
  ipra_rw [balance] using [subst_quadraticSeries]
  exact quadratic_add p k F R S d g _ hp hq hF hR

theorem marked_curve_series (p k F R S X d a A t r u h H : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (change :
      let c : TableContext Γ := ⟨pw p k,F,R,S,d,hq,hF,hR⟩
      Marked.Change (constantTable c a) (constantTable c A) (constantTable c t) (constantTable c r))
    (half : let q := pw p k
      Γ ⊢[PRAAx] coeffScale q F (pred q) t ≐ coeffScale q F two u)
    (balance : let q := pw p k
      Γ ⊢[PRAAx] h ≐ coeffAdd q F (coeffScale q F p u)
        (coeffMul q F R S (coeffPower q F R S r two) H)) :
    let q := pw p k
    let b : TableContext Γ := ⟨q,F,R,S,succ d,hq,hF,hR⟩
    let j := ofJet b
    let T := curveSeries p k F R S X d
    let D := jetRescale q F R S (succ d)
    j (D r (T A H))^2 =
      j (T a h)^2 * (1 + constant b t * j (D X (translatedX p k F R S d a))) := by
  intro q b j T D
  exact rescale_marked_square b r X (splitSeries p k F R S d A H) (splitSeries p k F R S d a h)
    t (translatedX p k F R S d a)
    (marked_split_series p k F R S d a A t r u h H hp hq hF hR change half balance)

#print axioms marked_split_series
#print axioms marked_curve_series

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
