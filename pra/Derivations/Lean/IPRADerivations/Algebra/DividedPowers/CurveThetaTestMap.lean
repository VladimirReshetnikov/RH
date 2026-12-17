import IPRADerivations.Algebra.DividedPowers.CurveThetaQuotient
import IPRADerivations.Algebra.DividedPowers.TableRestriction
import IPRADerivations.Algebra.DividedPowers.TableCoefficientMap
import IPRADerivations.Algebra.DividedPowers.TableEvaluationMap
import IPRADerivations.Algebra.DividedPowers.TableEvaluationLinear
import IPRADerivations.Algebra.DividedPowers.CurveMapModulus
import IPRADerivations.Algebra.FiniteSeries.JetMapRescale
import IPRADerivations.Algebra.FiniteSeries.JetRescaleLinear

/-! # Transport of the theta test of a curve along a coefficient homomorphism

`curveThetaTest c a β z k m P e` is an identity in the ring of divided-power
tables over the packet of `c`. A coefficient homomorphism `f` from the packet
of `c` to the packet of `b` induces the ring homomorphism `coefficientMap` of
table rings. Applied to the identity it gives the theta test of the image
curve over the packet of `b`, at the same table length
(`curve_theta_map`): the parameter `a`, the constant `β`, the speed `z` and
the coefficient list `P` are replaced by their images, the number `k` is
unchanged, and the constant `e` is replaced by its image.

The two moduli may differ; the only relation needed is
`(q − 1) mod Q = Q − 1`, which holds when the target modulus `Q` divides the
source modulus `q`. It is used for the sign in the equation of the curve.
Together with `curve_theta_restrict` this lowers the precision and the
length of a theta test. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.TableRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open Coefficients
open RationalMap

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

private theorem const_congr (q F N : PTm n) {U V : PTm n} (h : Γ ⊢[PRAAx] U ≐ V) :
    Γ ⊢[PRAAx] jetConst q F N U ≐ jetConst q F N V := by
  ipra_rw [h] using [subst_jetConst]

private theorem derivative_congr (q F M : PTm n) {U V : PTm n} (h : Γ ⊢[PRAAx] U ≐ V) :
    Γ ⊢[PRAAx] polyDerivative q F M U ≐ polyDerivative q F M V := by
  ipra_rw [h] using [subst_polyDerivative]

variable [ModularCoefficients] [UnitalCoefficients]

/-- The theta test of a curve is carried by a coefficient homomorphism to the theta test of the
image curve, at the same table length. -/
theorem curve_theta_map (c b : TableContext Γ) (f : PTm 2) (x : PTm n)
    (hom : Γ ⊢[PRAAx] coeffHom f c.q c.F c.R c.S b.q b.F b.R b.S x)
    (hpred : Γ ⊢[PRAAx] rem (pred c.q) b.q ≐ pred b.q)
    (a β z k m P : PTm n) (e : Carrier c) (h : curveThetaTest c a β z k m P e) :
    curveThetaTest (atLength b c.N) (inst2 f a x) (inst2 f β x) (inst2 f z x) k m
      (jetMap f (succ (succ (succ m))) x P)
      (coefficientMap c (atLength b c.N) f x hom (le_refl c.N) e) := by
  have posc := table_modulus_pos c
  have posb := table_modulus_pos b
  have val : ∀ T T' : PTm n, (Γ ⊢[PRAAx] jetMap f (succ c.N) x T ≐ T') →
      coefficientMap c (atLength b c.N) f x hom (le_refl c.N) (ofTable c T) =
        ofTable (atLength b c.N) T' := fun T T' hT =>
    (coefficientMap_table_long c (atLength b c.N) f x hom (le_refl c.N) (succ c.N) T
      (le_of_lt (Common.lt_succ_of_le (le_refl c.N)))).trans (of_table_congr (atLength b c.N) hT)
  have cst : ∀ u : PTm n, Γ ⊢[PRAAx] jetMap f (succ c.N) x (jetConst c.q c.F (succ c.N) u) ≐
      jetConst b.q b.F (succ c.N) (inst2 f u x) := fun u =>
    jet_map_const f _ _ _ _ _ _ _ _ _ _ _ hom
  have eX : Γ ⊢[PRAAx] jetMap f (succ c.N) x
      (sequence readX (succ c.N) (curveHistory c.q c.F c.R c.S a β c.N)) ≐
      sequence readX (succ c.N) (curveHistory b.q b.F b.R b.S (inst2 f a x) (inst2 f β x) c.N) :=
    (jet_map_curve_pair_modulus f c.q b.q c.F c.R c.S b.F b.R b.S x a β (inst2 f β x) c.N
      c.hq b.hq hpred c.hF c.hR b.hF b.hR hom).andE₁
  have eD : Γ ⊢[PRAAx] jetMap f (succ c.N) x (jetRescale c.q c.F c.R c.S (succ c.N) z
      (sequence readX (succ c.N) (curveHistory c.q c.F c.R c.S a β c.N))) ≐
      jetRescale b.q b.F b.R b.S (succ c.N) (inst2 f z x)
        (sequence readX (succ c.N) (curveHistory b.q b.F b.R b.S (inst2 f a x) (inst2 f β x) c.N)) :=
    (jet_map_rescale f _ _ _ _ _ _ _ _ _ _ _ _ hom).eqTrans
      (jet_rescale_congr _ _ _ _ _ (.eqRefl _) eX)
  have eK : Γ ⊢[PRAAx] jetMap f (succ c.N) x
      (jetConst c.q c.F (succ c.N) (coeffScalar c.q c.F c.R c.S k)) ≐
      jetConst b.q b.F (succ c.N) (coeffScalar b.q b.F b.R b.S k) :=
    (cst _).eqTrans (const_congr _ _ _
      ((coeff_map_scale_of_hom f _ _ _ _ _ _ _ _ _ _ _ c.hq c.hF c.hR b.hq b.hF b.hR hom).eqTrans
        (scalar_right_congr _ _ _ hom.andE₂.andE₁)))
  have eE : ∀ j Q Q' : PTm n, (Γ ⊢[PRAAx] jetMap f (succ j) x Q ≐ Q') →
      (Γ ⊢[PRAAx] jetMap f (succ c.N) x (evalTable c.q c.F c.R c.S j (succ c.N)
        (sequence readX (succ c.N) (curveHistory c.q c.F c.R c.S a β c.N)) Q) ≐
      evalTable b.q b.F b.R b.S j (succ c.N)
        (sequence readX (succ c.N) (curveHistory b.q b.F b.R b.S (inst2 f a x) (inst2 f β x) c.N))
        Q') := fun j Q Q' hQ =>
    (jet_map_eval_table f _ _ _ _ _ _ _ _ _ _ _ _ _ posc posb hom).eqTrans
      (eval_table_congr _ _ _ _ _ _ eX hQ)
  have d1 : Γ ⊢[PRAAx] jetMap f (succ (succ m)) x (polyDerivative c.q c.F (succ (succ m)) P) ≐
      polyDerivative b.q b.F (succ (succ m)) (jetMap f (succ (succ (succ m))) x P) :=
    jet_map_poly_derivative f _ _ _ _ _ _ _ _ _ _ _ c.hq c.hF c.hR b.hq b.hF b.hR hom
  have d2 : Γ ⊢[PRAAx] jetMap f (succ m) x
      (polyDerivative c.q c.F (succ m) (polyDerivative c.q c.F (succ (succ m)) P)) ≐
      polyDerivative b.q b.F (succ m)
        (polyDerivative b.q b.F (succ (succ m)) (jetMap f (succ (succ (succ m))) x P)) :=
    (jet_map_poly_derivative f _ _ _ _ _ _ _ _ _ _ _ c.hq c.hF c.hR b.hq b.hF b.hR hom).eqTrans
      (derivative_congr _ _ _ d1)
  have va := val _ _ (cst a)
  have vz := val _ _ (cst z)
  have vβ := val _ _ (cst β)
  have vk := val _ _ eK
  have vX := val _ _ eX
  have vD := val _ _ eD
  have v0 := val _ _ (eE (succ (succ m)) P _ (.eqRefl _))
  have v1 := val _ _ (eE (succ m) _ _ d1)
  have v2 := val _ _ (eE m _ _ d2)
  have key := congrArg (coefficientMap c (atLength b c.N) f x hom (le_refl c.N)) h
  simp only [thetaExponent, H, K, map_add, map_mul, map_sub, map_pow, map_ofNat,
    va, vz, vβ, vk, vX, vD, v0, v1, v2] at key
  simp only [curveThetaTest, thetaPolynomialTest, thetaExponent, H, K]
  exact key

#print axioms curve_theta_map

end LeanProofs.IPRA.Algebra.DividedPowers.TableRing
