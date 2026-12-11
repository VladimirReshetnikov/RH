import IPRADerivations.Core.OrderTactics
import IPRADerivations.Analysis.Integration.Moments.Even.GaussianFourierGridTelescope

/-! A common fine grid pays the two errors in the finite Fourier
integration-by-parts estimate. Its mesh pays the quadratic remainder;
its independent dyadic clock pays the accumulation of sample errors. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianFourierGridRate

open_ipra
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianCyclicExponentialSamples (sampleBound)
open GaussianFastValueCut (exponent query_budget)
open GaussianFourierGridTelescope
  (cellNumerator cellDenominator cell_den_positive gridData gridBody finite_fourier_integration_by_parts)
open GaussianNameRingLaws (three)
open GaussianRationalDistanceOrder (distance_radius_mono)
open GaussianRationalFiniteSum (sum)
open GaussianRationalHorner (positive_product)
open GaussianRationalMetric (distanceBounded qsub)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def intercept (a C : PTm n) : PTm n := two*(a+C)+C

def curvature (R k b a C E c d : PTm n) : PTm n :=
  let D := d*(E*E)
  let H := b*E
  let S := sampleBound R
  let M := intercept a C
  let P := k*C
  let G := (three*(c*M*(c*M))+three*c*D)*(C*C)
  let J := S*(P*P)
  G*(H*H)*S+num 6*(J*(D*D))+(three*S)*((c*M*C)*P)*(D*H)

def rounding (R : PTm n) : PTm n := num 20*sampleBound R+num 6*(num 6*sampleBound R+num 9)

def panels (s R k b a C E c d : PTm n) : PTm n :=
  one+(c*(C*intercept a C)+k*C+curvature R k b a C E c d)*unit (succ s)

def precision (s R N : PTm n) : PTm n := exponent (rounding R*N) (succ s)

private theorem joint_budget (p s R k b a C E N c d : PTm n)
    (hE : Γ ⊢[PRAAx] le one E)
    (hb : Γ ⊢[PRAAx] le one b) (hd : Γ ⊢[PRAAx] le one d)
    (mesh : Γ ⊢[PRAAx] le (curvature R k b a C E c d*unit (succ s)) N)
    (clock : Γ ⊢[PRAAx] le (rounding R*N*unit (succ s)) (unit p)) :
    Γ ⊢[PRAAx] le ((N*cellNumerator p R k b C (E*N) c d (intercept a C*N))*unit s)
      (one*cellDenominator p b (E*N) d) := by
  let A := curvature R k b a C E c d
  let B := rounding R
  let Z := d*(E*E)*(d*(E*E))*(b*E)*(b*E)
  let C5 := N*N*N*N*N
  let C6 := C5*N
  let U := unit p
  let V := unit s
  have hZ : Γ ⊢[PRAAx] le one Z := by ipra_pos with [hE, hb, hd] using [Z]
  have dyad : Γ ⊢[PRAAx] unit (succ s) ≐ two*V := (pw_succ two s).eqTrans (mul_comm _ _)
  have m : Γ ⊢[PRAAx] le (two*(A*V)) N := le_congr (by ipra_ring) (.eqRefl _)
    (le_congr (congrMul (.eqRefl A) dyad) (.eqRefl _) mesh)
  have c' : Γ ⊢[PRAAx] le (two*(B*N*V)) U := le_congr (by ipra_ring) (.eqRefl _)
    (le_congr (congrMul (.eqRefl (B*N)) dyad) (.eqRefl _) clock)
  have leftHalf : Γ ⊢[PRAAx] le (two*((A*C5*U)*V)) (Z*C6*U) := by
    have grow := mul_le_mul_right (C6*U) hZ
    have fund := mul_le_mul_left (C5*U) m
    exact le_trans (le_congr (by ipra_ring) (by dsimp only [C6]; ipra_ring) fund)
      (le_congr (one_mul _) (by ipra_ring) grow)
  have rightHalf : Γ ⊢[PRAAx] le (two*((B*Z*C6*N)*V)) (Z*C6*U) :=
    le_congr (by ipra_ring) (.eqRefl _) (mul_le_mul_left (Z*C6) c')
  have sum : Γ ⊢[PRAAx] le (two*((A*C5*U+B*Z*C6*N)*V)) (two*(Z*C6*U)) :=
    le_congr (by ipra_ring) (by ipra_ring) (add_le_add₂ leftHalf rightHalf)
  have funded := mul_le_cancel (d' := one) sum
  have num : Γ ⊢[PRAAx] (N*cellNumerator p R k b C (E*N) c d (intercept a C*N))*unit s ≐
      (A*C5*U+B*Z*C6*N)*V := by
    dsimp only [cellNumerator, A, B, Z, C6, C5, U, V, curvature, rounding]
    ipra_ring
  have den : Γ ⊢[PRAAx] one*cellDenominator p b (E*N) d ≐ Z*C6*U := by
    dsimp only [cellDenominator, Z, C6, C5, U]
    ipra_ring
  exact le_congr num.eqSymm den.eqSymm funded

/-- A funded mesh and clock can be selected independently of the
frequency, or advanced to pay extra endpoint errors. -/
theorem excess_clock_fourier_integration_by_parts (negative : Bool) (s p R k b a C E N c d : PTm n)
    (hR : Γ ⊢[PRAAx] le one R) (hb : Γ ⊢[PRAAx] le one b) (ha : Γ ⊢[PRAAx] le one a)
    (hC : Γ ⊢[PRAAx] le one C) (hE : Γ ⊢[PRAAx] le one E) (hN : Γ ⊢[PRAAx] le one N)
    (hc : Γ ⊢[PRAAx] le one c) (hd : Γ ⊢[PRAAx] le one d)
    (phaseCap : Γ ⊢[PRAAx] le (k*(a+C)) (R*(b*E)))
    (small : Γ ⊢[PRAAx] le (c*(C*(intercept a C*N))) (d*((E*N)*(E*N))))
    (phaseSmall : Γ ⊢[PRAAx] le (k*C) (b*(E*N)))
    (mesh : Γ ⊢[PRAAx] le (curvature R k b a C E c d*unit (succ s)) N)
    (clock : Γ ⊢[PRAAx] le (rounding R*N*unit (succ s)) (unit p)) :
    let x := gridData p R k b a C E N c d
    let f := gridBody false negative
    let g := gridBody true negative
    Γ ⊢[PRAAx] distanceBounded (qsub (inst2 f N x) (inst2 f zero x)) (sum g N x) one (unit s) := by
  intro x f g
  have cap : Γ ⊢[PRAAx] le (two*((a+C)*N)+C) (intercept a C*N) :=
    le_congr (by ipra_ring) (by unfold intercept; ipra_ring)
      (add_le_add_left (two*(a+C)*N)
        (le_congr (Common.mul_one_right C) (.eqRefl _) (mul_le_mul_left C hN)))
  have ph : Γ ⊢[PRAAx] le (k*((a+C)*N)) (R*(b*(E*N))) :=
    le_congr (by ipra_ring) (by ipra_ring) (mul_le_mul_right N phaseCap)
  have raw := finite_fourier_integration_by_parts negative p R k b a C E N c d (intercept a C*N)
    hR hb ha hC hE hN hc hd cap ph small phaseSmall
  have hD := cell_den_positive p b (E*N) d hb (positive_product _ _ hE hN) hd
  exact distance_radius_mono _ _ _ _ _ _ hD (unit_positive s)
    (joint_budget p s R k b a C E N c d hE hb hd mesh clock) raw

/-- A concretely specified cofinal mesh and clock give dyadic error in
the finite Gaussian Fourier endpoint identity, uniformly across its rows. -/
theorem scheduled_fourier_integration_by_parts (negative : Bool) (s R k b a C E c d : PTm n)
    (hR : Γ ⊢[PRAAx] le one R) (hb : Γ ⊢[PRAAx] le one b)
    (ha : Γ ⊢[PRAAx] le one a) (hC : Γ ⊢[PRAAx] le one C)
    (hE : Γ ⊢[PRAAx] le one E) (hc : Γ ⊢[PRAAx] le one c) (hd : Γ ⊢[PRAAx] le one d)
    (phaseCap : Γ ⊢[PRAAx] le (k*(a+C)) (R*(b*E))) :
    let N := panels s R k b a C E c d
    let p := precision s R N
    let x := gridData p R k b a C E N c d
    let f := gridBody false negative
    let g := gridBody true negative
    Γ ⊢[PRAAx] distanceBounded (qsub (inst2 f N x) (inst2 f zero x)) (sum g N x) one (unit s) := by
  intro N p x f g
  let M := intercept a C*N
  let K := c*(C*intercept a C)
  let L := k*C
  let A := curvature R k b a C E c d
  let U := unit (succ s)
  have hN : Γ ⊢[PRAAx] le one N := le_add_right one _
  have hB := positive_product (Γ := Γ) E N hE hN
  have budget : Γ ⊢[PRAAx] le ((K+L+A)*U) N := le_add_left _ _
  have curFund := le_trans (mul_le_mul_right U (le_add_left A (K+L))) budget
  have clockFund := query_budget (Γ := Γ) (rounding R*N) (succ s)
  have cap : Γ ⊢[PRAAx] le (two*((a+C)*N)+C) M :=
    le_congr (by ipra_ring) (by dsimp only [M, intercept]; ipra_ring)
      (add_le_add_left (two*(a+C)*N)
        (le_congr (Common.mul_one_right C) (.eqRefl _) (mul_le_mul_left C hN)))
  have ph : Γ ⊢[PRAAx] le (k*((a+C)*N)) (R*(b*(E*N))) :=
    le_congr (by ipra_ring) (by ipra_ring) (mul_le_mul_right N phaseCap)
  have kPos : Γ ⊢[PRAAx] le K (K+L+A) := le_trans (le_add_right K L) (le_add_right _ A)
  have lPos : Γ ⊢[PRAAx] le L (K+L+A) := le_trans (le_add_left L K) (le_add_right _ A)
  have smallK : Γ ⊢[PRAAx] le K N :=
    le_trans (le_congr (Common.mul_one_right K) (.eqRefl _) (mul_le_mul_left K (unit_positive (succ s))))
      (le_trans (mul_le_mul_right U kPos) budget)
  have smallL : Γ ⊢[PRAAx] le L N :=
    le_trans (le_congr (Common.mul_one_right L) (.eqRefl _) (mul_le_mul_left L (unit_positive (succ s))))
      (le_trans (mul_le_mul_right U lPos) budget)
  have hD := cell_den_positive p b (E*N) d hb hB hd
  have fit : Γ ⊢[PRAAx] le (c*(C*M)) (d*((E*N)*(E*N))) := by
    have base : Γ ⊢[PRAAx] le one (d*(E*E)) := by ipra_pos with [hd, hE]
    have enlarged := mul_le_mul_right (N*N) base
    exact le_trans
      (le_congr (by dsimp only [K, M]; ipra_ring) (.eqRefl _) (mul_le_mul_right N smallK))
      (le_congr (one_mul _) (by ipra_ring) enlarged)
  have pfit : Γ ⊢[PRAAx] le (k*C) (b*(E*N)) := by
    have h := positive_product (Γ := Γ) b E hb hE
    exact le_trans smallL (le_congr (one_mul N) (by ipra_ring) (mul_le_mul_right N h))
  have raw := finite_fourier_integration_by_parts negative p R k b a C E N c d M
    hR hb ha hC hE hN hc hd cap ph fit pfit
  exact distance_radius_mono _ _ _ _ _ _ hD (unit_positive s)
    (joint_budget p s R k b a C E N c d hE hb hd curFund clockFund) raw

#print axioms excess_clock_fourier_integration_by_parts
#print axioms scheduled_fourier_integration_by_parts

end LeanProofs.IPRA.Analysis.GaussianFourierGridRate
