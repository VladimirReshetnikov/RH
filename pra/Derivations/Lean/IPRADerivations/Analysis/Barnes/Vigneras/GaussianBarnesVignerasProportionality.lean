import IPRADerivations.Analysis.Barnes.Vigneras.GaussianBarnesVignerasLogQuotient
import IPRADerivations.Analysis.Exponential.Names.Derivatives.GaussianNamedExponentialDifferenceIdentity
import IPRADerivations.Analysis.Names.Arithmetic.NameTactics

/-!
# Recover the candidate value from the real Barnes logarithmic quotient

The actual exponential of the log quotient times the original Barnes
value recovers the candidate. Equivalence of quotients with the value at
one therefore yields proportionality with the candidate's value at one.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianBarnesVignerasProportionality

open_ipra
open GaussianBarnesCanonicalHyperfactorial (barnesData barnes_regular)
open GaussianBarnesCanonicalPositiveLogarithm (default_source)
open GaussianBarnesCanonicalPositiveLogarithmRecurrence (exponential_barnes)
open GaussianGammaFiniteApproximantName (exponential_input exponentialInputData)
open GaussianNameArithmetic (multiplyF multiplyData)
open GaussianNameBounds (U)
open GaussianNameEquivalence (crossEquivalent)
open GaussianNameRingLaws (negativeF negativeData oneF zeroF)

variable {n : ℕ} {Γ : List (Fm PTm n)}

local notation "L" => GaussianBarnesCanonicalPositiveLogarithm.nameF
local notation "ld" => GaussianBarnesCanonicalPositiveLogarithm.data
local notation "Log" => GaussianNamedPositiveLogarithm.nameF
local notation "logd" => GaussianNamedPositiveLogarithm.data
local notation "Q" => GaussianBarnesVignerasLogQuotient.nameF
local notation "qd" => GaussianBarnesVignerasLogQuotient.data
local notation "G" => GaussianBarnesCanonicalValue.nameF
local notation "E" => GaussianRadiusExponentialName.nameF
local notation "ed" => GaussianRadiusExponentialName.data
local notation "ereg" => GaussianRadiusExponentialName.name_regular

theorem exponential_clears (f : PR 2) (a b x P T : PTm n)
    (ha : Γ ⊢[PRAAx] le one a) (hb : Γ ⊢[PRAAx] le one b)
    (hx : Γ ⊢[PRAAx] GaussianNamedPositiveLogarithm.source f x P T) : Γ ⊢[PRAAx]
    crossEquivalent (multiplyF (E (Q f)) G) f
      (multiplyData (E (Q f)) G (exponentialInputData (Q f) (qd a b x P)) (barnesData a b)) x := by
  let F := Log f
  let p := logd x P
  let l := ld a b (a+b)
  let q := qd a b x P
  let R := GaussianCompactLogarithmBounds.radius P T
  let S := U L l
  let u := ed R p
  let v := ed S (negativeData l)
  let w := ed S l
  have fr := GaussianNamedPositiveLogarithm.exponential_input f x P T hx
  have lr := exponential_input L l (GaussianBarnesCanonicalPositiveLogarithm.regular _ _ _ (default_source a b ha hb))
  have nr := GaussianExponentialInverse.negative_input L S l lr
  have qr := exponential_input (Q f) q (GaussianBarnesVignerasLogQuotient.regular f a b x P T ha hb hx)
  have _addition := GaussianGammaFoldedApproximantBalance.exponential_product_equivalent F (negativeF L) (Q f)
    R S (U (Q f) q) p (negativeData l) q fr nr qr (GaussianNameEquivalence.cross_refl _ _ qr.andE₁)
  have _fu := ereg F R p fr
  have _nv := ereg (negativeF L) S (negativeData l) nr
  have _lw := ereg L S l lr
  have _hInv : Γ ⊢[PRAAx] crossEquivalent (multiplyF (E L) (E (negativeF L))) oneF
      (multiplyData (E L) (E (negativeF L)) w v) l :=
    GaussianExponentialInverse.exponential_inverse L S l lr
  have _hBarn := exponential_barnes a b ha hb
  have _hRec : Γ ⊢[PRAAx] crossEquivalent (E F) f u x :=
    GaussianNamedPositiveLogarithmExponential.original_recovery f x P T hx
  ipra_name_ring using [exponentialInputData]

private theorem barnes_at_one : Γ ⊢[PRAAx] crossEquivalent G oneF (barnesData (one : PTm n) one) zero := by
  let x := ld (one : PTm n) one (one+one)
  have h : Γ ⊢[PRAAx] le one (one : PTm n) := le_refl _
  have r := GaussianBarnesCanonicalPositiveLogarithm.regular _ _ _ (default_source one one h h)
  have _same := GaussianExponentialRadiusIndependence.independent_radii_proper L zeroF (U L x) one x zero
    (exponential_input _ _ r) (GaussianExponentialInverse.zero_input _ _)
    (GaussianBarnesCanonicalPositiveLogarithmRecurrence.normalization one h)
  have _hBarn := exponential_barnes one one h h
  have _hZ := GaussianExponentialInverse.zero_exponential_cross (Γ := Γ) (one : PTm n) zero
  ipra_name_chain using [exponentialInputData]

theorem proportional (f : PR 2) (a b x o P T M N : PTm n)
    (ha : Γ ⊢[PRAAx] le one a) (hb : Γ ⊢[PRAAx] le one b)
    (hx : Γ ⊢[PRAAx] GaussianNamedPositiveLogarithm.source f x P T)
    (ho : Γ ⊢[PRAAx] GaussianNamedPositiveLogarithm.source f o M N)
    (he : Γ ⊢[PRAAx] crossEquivalent (Q f) (Q f) (qd a b x P) (qd one one o M)) :
    Γ ⊢[PRAAx] crossEquivalent f (multiplyF f G) x (multiplyData f G o (barnesData a b)) := by
  have h : Γ ⊢[PRAAx] le one (one : PTm n) := le_refl _
  have ir := exponential_input _ _ (GaussianBarnesVignerasLogQuotient.regular f a b x P T ha hb hx)
  have is := exponential_input _ _ (GaussianBarnesVignerasLogQuotient.regular f one one o M N h h ho)
  have _ho := ho.andE₁
  have _g1 := barnes_regular one one h
  have _vr := ereg _ _ _ is
  have _atOne := exponential_clears f one one o M N h h ho
  have _hClear := exponential_clears f a b x P T ha hb hx
  have _hOne := barnes_at_one (Γ := Γ)
  have _eq := GaussianExponentialRadiusIndependence.independent_radii_proper (Q f) (Q f) _ _ _ _ ir is he
  have _g := barnes_regular a b hb
  ipra_name_ring using [exponentialInputData]

theorem actual_Barnes_candidate_proportional_from_quotient_constancy_closed (f : PR 2) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 8
      (let a := var 0
       let b := var 1
       let x := var 2
       let o := var 3
       let P := var 4
       let T := var 5
       let M := var 6
       let N := var 7
       ((le one a ⋏ le one b) ⋏
         (GaussianNamedPositiveLogarithm.source f x P T ⋏ GaussianNamedPositiveLogarithm.source f o M N)) ⟶
       crossEquivalent (Q f) (Q f) (qd a b x P) (qd one one o M) ⟶
       crossEquivalent f (multiplyF f G) x (multiplyData f G o (barnesData a b))) :=
  closeUniv 8 (.impI (.impI (proportional f _ _ _ _ _ _ _ _ Prf.hyp1.andE₁.andE₁ Prf.hyp1.andE₁.andE₂
    Prf.hyp1.andE₂.andE₁ Prf.hyp1.andE₂.andE₂ Prf.hyp0)))

theorem normalized (f : PR 2) (a b x o P T M N : PTm n)
    (ha : Γ ⊢[PRAAx] le one a) (hb : Γ ⊢[PRAAx] le one b)
    (hx : Γ ⊢[PRAAx] GaussianNamedPositiveLogarithm.source f x P T)
    (ho : Γ ⊢[PRAAx] GaussianNamedPositiveLogarithm.source f o M N)
    (he : Γ ⊢[PRAAx] crossEquivalent (Q f) (Q f) (qd a b x P) (qd one one o M))
    (h₁ : Γ ⊢[PRAAx] crossEquivalent f oneF o o) : Γ ⊢[PRAAx] crossEquivalent f G x (barnesData a b) := by
  have _hProp := proportional f a b x o P T M N ha hb hx ho he
  have _g := barnes_regular a b hb
  ipra_name_ring

theorem actual_normalized_Barnes_candidate_from_quotient_constancy_closed (f : PR 2) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 8
      (let a := var 0
       let b := var 1
       let x := var 2
       let o := var 3
       let P := var 4
       let T := var 5
       let M := var 6
       let N := var 7
       ((le one a ⋏ le one b) ⋏
         (GaussianNamedPositiveLogarithm.source f x P T ⋏ GaussianNamedPositiveLogarithm.source f o M N)) ⟶
       crossEquivalent (Q f) (Q f) (qd a b x P) (qd one one o M) ⟶
       crossEquivalent f oneF o o ⟶ crossEquivalent f G x (barnesData a b)) :=
  closeUniv 8 (.impI (.impI (.impI (normalized f _ _ _ _ _ _ _ _ Prf.hyp1.wk.andE₁.andE₁ Prf.hyp1.wk.andE₁.andE₂
    Prf.hyp1.wk.andE₂.andE₁ Prf.hyp1.wk.andE₂.andE₂ Prf.hyp1 Prf.hyp0))))

end LeanProofs.IPRA.Analysis.GaussianBarnesVignerasProportionality
