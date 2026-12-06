import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderMellinCutoffDecay

/-! A single cleared strict-right margin controls both exponent shifts
in the actual upper Mellin endpoint. -/

set_option autoImplicit false
set_option maxHeartbeats 1050000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderMellinStrictRight

open_ipra
open LeanProofs.IPRA.Analysis
open ComplexLogarithmRemainder (re)
open GaussianEulerIntegrandName (coefficient coefficient_represents)
open GaussianEulerVerticalNativeProjection (argument real_coordinate)
open GaussianGammaEulerHeadShift (shifted)
open GaussianNamedDifferenceQuotient (separated)
open GaussianRationalHorner (positive_product scalar_congr)
open GaussianRationalMetric (bounded)
open PrimeRemainderMellinCutoffDecay (endpoint_at_integer_cutoff)
open PrimeRemainderMellinDecayBenchmark (reference reference_coefficient)
open RationalArgmin (rationalLE)
open RationalArithmetic (represents)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The original Mellin parameter is z/B = −s. This is Re(s) ≥ 1+1/W. -/
def gap (z B W : PTm n) : Fm PTm n :=
  zle (ZT.ofNat W*(re z+ZT.ofNat B)) (-(ZT.ofNat B))
@[simp] theorem subst_gap {m : ℕ} (σ : Fin n → PTm m) (z B W : PTm n) :
    (gap z B W).subst σ = gap (Syn.subst σ z) (Syn.subst σ B) (Syn.subst σ W) := by
  have e (u v : ZT n) : (zle u v).subst σ = zle (u.subst σ) (v.subst σ) := by
    simp only [zle,subst_le,PTm.subst_add,ZT.subst]
  simp only [gap,e,ZT.subst_mul,ZT.subst_add,ZT.subst_neg,ZT.subst_ofNat,ComplexLogarithmRemainder.subst_re]

private theorem shifted_real (z B : PTm n) :
    Γ ⊢[PRAAx] ZT.eq (re (shifted z B)) (re z+ZT.ofNat B) := by
  apply ZT.derive
  simp only [shifted, GaussianGammaEulerHeadLower.translated, GaussianRootAlgebra.re_add,
    GaussianRootAlgebra.re_scale, GaussianRootAlgebra.re_one, ZT.toZ_add, ZT.toZ_ofNat]
  ipra_simps
  ring

private theorem coefficient_projection_represents (z B : PTm n) (hB : Γ ⊢[PRAAx] le one B) :
    Γ ⊢[PRAAx] represents (fstT (coefficient (argument z) B)) (re z-ZT.ofNat B) B := by
  apply scalar_congr (.eqRefl _) ?_ (.eqRefl _) (coefficient_represents (argument z) B hB).andE₁
  apply ZT.derive
  rw [GaussianRootAlgebra.re_sub,ZT.toZ_eq (real_coordinate (Γ := Γ) z)]
  simp only [GaussianRootAlgebra.re_scale,GaussianRootAlgebra.re_one,ZT.toZ_sub,ZT.toZ_ofNat]
  ring

private theorem reference_represents (W : PTm n) (hW : Γ ⊢[PRAAx] le one W) :
    Γ ⊢[PRAAx] represents (fstT (coefficient (reference W) W)) (-(ZT.ofNat one)) W := by
  have raw := GaussianRationalMetric.qnegative_represents _ _ _
    (GaussianDominantPairAlgebra.radius_represents one W hW)
  apply scalar_congr (congrFst (reference_coefficient W hW)).eqSymm ?_ (.eqRefl _) raw.andE₁
  apply ZT.derive
  simp only [GaussianDominantPairAlgebra.radiusNumerator, GaussianRootAlgebra.re_neg,
    ComplexLogarithmRemainder.eval_re_code,ZT.toZ_neg]

private theorem projected_order (y B W : PTm n) (hB : Γ ⊢[PRAAx] le one B) (hW : Γ ⊢[PRAAx] le one W)
    (h : Γ ⊢[PRAAx] zle (ZT.ofNat W*(re y-ZT.ofNat B)) (-(ZT.ofNat B))) :
    Γ ⊢[PRAAx] rationalLE (fstT (coefficient (argument y) B)) (fstT (coefficient (reference W) W)) := by
  apply RationalArithmetic.order_of_representations _ _ _ _ B W
    (coefficient_projection_represents y B hB) (reference_represents W hW) hB hW
  apply PolynomialBisection.zle_congr (u := ZT.ofNat W*(re y-ZT.ofNat B)) (v := -(ZT.ofNat B)) _ _ h
  all_goals
    simp only [ZT.toZ_mul,ZT.toZ_sub,ZT.toZ_neg,ZT.toZ_ofNat]
    try ipra_simps
    ring

theorem shifted_orders (z B W : PTm n) (hB : Γ ⊢[PRAAx] le one B) (hW : Γ ⊢[PRAAx] le one W)
    (h : Γ ⊢[PRAAx] gap z B W) :
    Γ ⊢[PRAAx] rationalLE (fstT (coefficient (argument (shifted (shifted z B) B)) B))
      (fstT (coefficient (reference W) W)) ⋏
    rationalLE (fstT (coefficient (argument (shifted z B)) B))
      (fstT (coefficient (reference W) W)) := by
  have e := ZT.toZ_eq (shifted_real (Γ := Γ) z B)
  have f := ZT.toZ_eq (shifted_real (Γ := Γ) (shifted z B) B)
  have low := zle_toZ h
  refine .andI (projected_order _ B W hB hW ?_) (projected_order _ B W hB hW ?_)
  · apply PolynomialBisection.zle_congr (u := ZT.ofNat W*(re z+ZT.ofNat B)) (v := -(ZT.ofNat B)) _ rfl h
    rw [ZT.toZ_mul,ZT.toZ_mul,ZT.toZ_sub,f]
    simp only [ZT.toZ_add,e]
    ring
  · let a := ZT.ofNat W*(re z+ZT.ofNat B)
    let b := -(ZT.ofNat B)
    apply zle_of_toZ (PolynomialBisection.slack a b+W*B)
    simp only [a,b,PolynomialBisection.slack,ZT.toZ_mul,ZT.toZ_add,ZT.toZ_sub,ZT.toZ_neg,ZT.toZ_ofNat,
      Q.mk_mul,Q.mk_add,map_mul,map_add] at low ⊢
    simp only [e,ZT.toZ_add,ZT.toZ_ofNat]
    linear_combination low

theorem original_endpoint_decay (p z R B m E W b : PTm n)
    (hE : Γ ⊢[PRAAx] le one E) (hW : Γ ⊢[PRAAx] le one W)
    (hR : Γ ⊢[PRAAx] le one R) (hb : Γ ⊢[PRAAx] le one b) (hm : Γ ⊢[PRAAx] le one m)
    (paid : Γ ⊢[PRAAx] le E (GaussianCoefficientNameBounds.unit p))
    (s : Γ ⊢[PRAAx] separated z B) (s' : Γ ⊢[PRAAx] separated (shifted z B) B)
    (hw : Γ ⊢[PRAAx] GaussianEulerExponentCompactBounds.source (shifted (shifted z B) B) R B one)
    (hv : Γ ⊢[PRAAx] GaussianEulerExponentCompactBounds.source (shifted z B) R B one)
    (hmarg : Γ ⊢[PRAAx] gap z B W) :
    Γ ⊢[PRAAx] bounded (PrimeRemainderMellinDirichletAtom.endpoint p z B m (pw E W*b) b) ((num 8)*B) E := by
  let T := pw E W
  have ht : Γ ⊢[PRAAx] le one T := pw_one_le hE W
  have pos := positive_product (Γ := Γ) _ _ hb ht
  have both := shifted_orders z B W s.andE₁ hW hmarg
  have est := endpoint_at_integer_cutoff p z R B m E W b hE hW hR hm paid s s'
    (.andI (.andI hw.andE₁ hw.andE₂.andE₂) (.andI pos hb))
    (.andI (.andI hv.andE₁ hv.andE₂.andE₂) (.andI pos hb)) both.andE₁ both.andE₂
  have read : Γ ⊢[PRAAx] PrimeRemainderMellinDirichletAtom.endpoint p z B m (b*T) b ≐
      PrimeRemainderMellinDirichletAtom.endpoint p z B m (T*b) b := by
    ipra_congr (PrimeRemainderMellinDirichletAtom.endpoint (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) : PTm 6) with
      [.eqRefl p,.eqRefl z,.eqRefl B,.eqRefl m,mul_comm b T,.eqRefl b] using
      [PrimeRemainderMellinDirichletAtom.endpoint,PrimeRemainderMellinHinge.paired,GaussianEulerPowerIncrement.point]
  exact GaussianRationalReciprocal.bound_congr read (.eqRefl _) (.eqRefl _) est

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderMellinStrictRight
