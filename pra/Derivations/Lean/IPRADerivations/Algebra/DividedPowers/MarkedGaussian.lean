import IPRADerivations.Algebra.DividedPowers.MarkedTheta
import IPRADerivations.Algebra.DividedPowers.ThetaPoint
import IPRADerivations.Algebra.DividedPowers.TableCoefficient
import IPRADerivations.Algebra.DividedPowers.TableGaussian

/-! # Gaussian normalization at the two marked points

The exponent correction e is the negative logarithmic second
derivative of the Gaussian. Each Gaussian uses the common argument,
so the rescaling of its coefficient has already been performed. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.TableRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open Coefficients

variable [Coefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}
variable (c : TableContext Γ)

theorem theta_point_gaussian {a b : PTm n} {s : Carrier c}
    (p : ThetaPoint c a b s) (z e : PTm n) (hz : constantTable c z = s) :
    let M := succ c.N
    let v := jetAdd c.q c.F M (jetAct c.q c.F c.R c.S M z p.v) (jetMonomial c.q c.F M one e)
    let f := tableMul c.q c.F c.R c.S M p.f (gaussian c.q c.F c.R c.S M e)
    (Γ ⊢[PRAAx] entry v zero ≐ coeffZero c.q c.F) ∧
    (Γ ⊢[PRAAx] entry f zero ≐ coeffUnit c.q c.F c.R c.S) ∧
    slope c v = s^2 * (ofTable c b + ofTable c p.x) + constantTable c e ∧
    slope c f = -ofTable c v * ofTable c f := by
  intro M v f
  have pos := Common.one_le_succ (Γ := Γ) c.N
  have nil := (jet_act_at c.q c.F c.R c.S M z p.v zero pos).eqTrans
    ((mul_pair_congr _ _ _ _ (.eqRefl _) p.iv).eqTrans (empty_product _ _ _ _ _))
  refine ⟨(jet_add_at _ _ _ _ _ _ pos).eqTrans
    ((sum_congr _ _ nil (linear_initial _ _ _ _ pos)).eqTrans (empty_add_empty _ _)),
    table_mul_initial_unit c p.init (gaussian_initial _ _ _ _ _ _ pos),?_,?_⟩
  · unfold v
    unfold constantTable at hz ⊢
    rw [slope_add c _ _ _ (le_refl _), slope_act c _ _ _ (le_refl _), hz, p.theta.1,
      slope_linear, sq, _root_.mul_assoc]
  · unfold v f
    unfold constantTable at hz
    rw [slope_mul_log c p.theta.2 (slope_gaussian c e), of_table_add_long c _ _ _ (le_succ_self _),
      of_table_act_long c _ _ _ (le_succ_self _), hz]
    ring

theorem marked_theta_points {a b A B : PTm n} (t r m e E : PTm n)
    (p : ThetaPoint c a b (constantTable c m))
    (P : ThetaPoint c A B (constantTable c m * constantTable c r))
    (ha : slope c a = 0) (hA : slope c A = 0)
    (change : Marked.Change (ofTable c a) (ofTable c A) (constantTable c t) (constantTable c r))
    (balance : constantTable c m^2 * (ofTable c b - constantTable c r^2 * ofTable c B) +
      constantTable c e - constantTable c E = constantTable c m^2 * constantTable c t) :
    let M := succ c.N
    let j := ofTable (atLength c M)
    let G z := j (gaussian c.q c.F c.R c.S M z)
    (j P.f * G E)^2 = (j p.f * G e)^2 * (1 + constantTable (atLength c M) t * j p.x) := by
  let M := succ c.N
  let Z := jetConst c.q c.F M
  let w := coeffMul c.q c.F c.R c.S m r
  let u := velocity c.q c.F c.R c.S M a p.x p.y
  let U := velocity c.q c.F c.R c.S M A P.x P.y
  have len := le_succ_self (Γ := Γ) c.N
  have pos := Common.one_le_succ (Γ := Γ) c.N
  have full := le_refl (Γ := Γ) M
  have short (z : PTm n) : ofTable c (Z z) = constantTable c z := of_table_const_long c M z len
  have ch : Marked.Change (ofTable c a) (ofTable c A) (ofTable c (Z t)) (ofTable c (Z r)) := by
    rw [short,short]
    exact change
  have iu := velocity_initial _ _ c.R c.S M a p.x p.y pos p.ix p.iy
  have iU := velocity_initial _ _ c.R c.S M A P.x P.y pos P.ix P.iy
  have hu := velocity_square c M a p.x p.y len p.point
  have sx := slope_x_velocity c M a p.x p.y _ len p.move
  have su := slope_velocity c M a p.x p.y _ full ha p.move
  have sX := slope_x_velocity c M A P.x P.y _ len P.move
  have sU := slope_velocity c M A P.x P.y _ full hA P.move
  simp only [← short m, ← short r] at sx su sX sU
  have xy := marked_coordinate c (Z t) (Z r) p.x u P.x U _ _ _ ch
    (curve_constant_slope c t) (curve_constant_slope c r) p.ix iu P.ix iU hu sx su sX sU
  have hx := congrArg (restrict (atLength c M) c.N len) xy.1
  simp only [map_mul,map_add,map_one,map_pow] at hx
  obtain ⟨iv,if₀,sv,sf⟩ := theta_point_gaussian c p m e rfl
  obtain ⟨iV,iF,sV,sF⟩ := theta_point_gaussian c P w E (constant_table_mul c m r)
  refine marked_theta_of_coordinate c (Z t) (Z m) p.x u P.x _ _ _ _ _ (ofTable c (Z r))
    (curve_constant_slope c t) (curve_constant_slope c m) ch.tangent ch.speed p.ix iu iv iV
    if₀ iF hu sx su hx ?_ sf sF
  rw [sV,sv,short,short,short]
  linear_combination -balance

#print axioms theta_point_gaussian
#print axioms marked_theta_points

end LeanProofs.IPRA.Algebra.DividedPowers.TableRing
