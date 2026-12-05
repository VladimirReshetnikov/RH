import IPRADerivations.AnalyticNumberTheory.GRH.Euler.Reciprocal.NonrealEulerDiskFactor
import IPRADerivations.Analysis.Polynomials.RootFinding.GaussianRootAlgebra

/-! Apply the disk inequality to the signed Gaussian numerators from
which rational Euler factors are constructed. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.NonrealEulerGaussianDiskFactor

open_ipra
open LeanProofs.IPRA.Analysis.ComplexLogarithmRemainder (re im mul scale oneCode normSq normSq_eval)
open LeanProofs.IPRA.Analysis.GaussianRootAlgebra
  (sub re_sub im_sub re_scale im_scale re_one im_one re_mul im_mul)
open NonrealEulerDiskFactor (firstFactor secondFactor disk_factor_nonnegative)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (Q.mk Γ t)

/-- Numerator of 1-rz at denominator (T+V)L, for r=T/(T+V)
and z represented by the Gaussian code a over L. -/
def firstCode (T V L a : PTm n) : PTm n :=
  sub (scale ((T+V)*L) oneCode) (scale T a)

/-- Numerator of 1-rz² at denominator (T+V)L². -/
def secondCode (T V L a : PTm n) : PTm n :=
  sub (scale ((T+V)*(L*L)) oneCode) (scale T (mul a a))

private theorem first_eval (T V U W a : PTm n)
    (hCoord : Γ ⊢[PRAAx] ZT.eq (re a) (ZT.ofNat U-ZT.ofNat W)) :
    ZT.toZ Γ (firstFactor T V U W (normSq a)) = 𝔞(normSq (firstCode T V (U+W) a)) := by
  have h := ZT.toZ_eq hCoord
  simp only [firstFactor,firstCode,ZT.toZ_add,ZT.toZ_sub,ZT.toZ_mul,ZT.toZ_ofNat] at h ⊢
  simp only [normSq_eval,re_sub,im_sub,re_scale,im_scale,re_one,im_one]
  rw [← h]
  ipra_simps
  ring

private theorem second_eval (T V U W a : PTm n)
    (hCoord : Γ ⊢[PRAAx] ZT.eq (re a) (ZT.ofNat U-ZT.ofNat W)) :
    ZT.toZ Γ (secondFactor T V U W (normSq a)) = 𝔞(normSq (secondCode T V (U+W) a)) := by
  have h := ZT.toZ_eq hCoord
  simp only [secondFactor,secondCode,ZT.toZ_add,ZT.toZ_sub,ZT.toZ_mul,ZT.toZ_ofNat] at h ⊢
  simp only [normSq_eval,re_sub,im_sub,re_scale,im_scale,re_one,im_one,re_mul,im_mul]
  rw [← h]
  ipra_simps
  ring

private def zFourth (a : ZT n) : ZT n := (a*a)*(a*a)

private theorem z_fourth_eval (a : ZT n) :
    ZT.toZ Γ (zFourth a) = (ZT.toZ Γ a)^4 := by
  simp only [zFourth,ZT.toZ_mul]
  ring

private theorem power_eval (a : PTm n) (k : ℕ) :
    𝔞(pw a (num k)) = 𝔞(a)^k := by
  induction k with
  | zero =>
    change 𝔞(pw a zero) = 𝔞(a)^0
    rw [natEq (pw_zero (Γ := Γ) a),Q.mk_one,map_one,pow_zero]
  | succ k ih =>
    change 𝔞(pw a (succ (num k))) = 𝔞(a)^(k+1)
    rw [natEq (pw_succ (Γ := Γ) a (num k)),Q.mk_mul,map_mul,ih,pow_succ]

/-- Cleared natural inequality for the actual Gaussian norms of the
factors 1-rz and 1-rz², for a sample z of radius at most one. -/
theorem gaussian_disk_factor (T V U W a : PTm n)
    (hCoord : Γ ⊢[PRAAx] ZT.eq (re a) (ZT.ofNat U-ZT.ofNat W))
    (hNorm : Γ ⊢[PRAAx] le (normSq a) ((U+W)*(U+W))) :
    let A := normSq (firstCode T V (U+W) a)
    let B := normSq (secondCode T V (U+W) a)
    Γ ⊢[PRAAx] le
      (pw V (num 6)*pw A (num 4)*B)
      (pw (T+V) (num 16)*pw (U+W) (num 12)) := by
  let L := U+W
  let N := normSq a
  let X := firstFactor T V U W N
  let Y := secondFactor T V U W N
  let A := normSq (firstCode T V L a)
  let B := normSq (secondCode T V L a)
  have heA : ZT.toZ Γ X = 𝔞(A) := first_eval T V U W a hCoord
  have heB : ZT.toZ Γ Y = 𝔞(B) := second_eval T V U W a hCoord
  have hA : Γ ⊢[PRAAx] zle (ZT.ofNat zero) X := by
    refine zle_of_comb (𝔞(A)) ?_ (nn_term A)
    rw [heA,ZT.toZ_ofNat,Q.mk_zero,map_zero,sub_zero]
  have hB : Γ ⊢[PRAAx] zle (ZT.ofNat zero) Y := by
    refine zle_of_comb (𝔞(B)) ?_ (nn_term B)
    rw [heB,ZT.toZ_ofNat,Q.mk_zero,map_zero,sub_zero]
  have h := disk_factor_nonnegative T V U W N hNorm hA hB
  refine le_of_comb (zsl h) ?_ (nn_zsl h)
  rw [zsl_def]
  let d := ZT.ofNat (T+V)
  let v := ZT.ofNat V
  let l := ZT.ofNat L
  change _ = ZT.toZ Γ (zFourth (zFourth d)*(zFourth l*zFourth l*zFourth l))
    - ZT.toZ Γ ((zFourth v*v*v)*zFourth X*Y)
  simp only [ZT.toZ_mul,z_fourth_eval,heA,heB,d,v,l,ZT.toZ_ofNat,Q.mk_mul,map_mul,power_eval]
  change 𝔞(T+V)^16*𝔞(L)^12-𝔞(V)^6*𝔞(A)^4*𝔞(B) =
    (𝔞(T+V)^4)^4*(𝔞(L)^4*𝔞(L)^4*𝔞(L)^4)-(𝔞(V)^4*𝔞(V)*𝔞(V))*𝔞(A)^4*𝔞(B)
  ring

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.NonrealEulerGaussianDiskFactor
