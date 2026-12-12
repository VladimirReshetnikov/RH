import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Bounds.PrincipalRegularizedCofinalTail
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Samples.PrincipalRawResidualBand

/-! Close the last partial geometric band and incomplete residue
block at the original numerical cutoff. -/

set_option autoImplicit false
set_option maxHeartbeats 140000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalRawTerminalCutoff

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalDistanceOrder (distance_congr distance_triangle_same)
open PrincipalRegularizedCofinalTail (cutoff bandLength widthFactor cutoff_monotone commonPhaseClock cofinal_at_later)
open PrincipalRegularizedBandSchedule (phaseClock band_at_later)
open PrincipalRawResidualBand (residual_at_later)
open PrincipalMeanFreePrefix (regularizingFactor)
open PrincipalTaylorSharedObservation (rawCorrected)
open RawCharacterWeightedPhaseAgreement (coordinate displacement)
open RawCharacterRealWeightAgreement (rawClock)
open LeanProofs.IPRA.Foundations.DemandClosure (maximum maximum_left maximum_right)
open GaussianRootSchedule (binaryLength binary_length_correct binary_length_minimal)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def alignedStop (N q : PTm n) : PTm n := q*quo N q
def finalWidth (N q d u : PTm n) : PTm n := monus (quo N q) (unit (d*u))

def finalBandClock (N q u a b tpos tneg den B d : PTm n) : PTm n :=
  phaseClock (cutoff q d u) (q*finalWidth N q d u) a b tpos tneg den B d u

def residualClock (N q u a b tpos tneg den B d : PTm n) : PTm n :=
  phaseClock (alignedStop N q) (rem N q) a b tpos tneg den B d u

/-- One clock covers the complete bands and both final partial pieces. -/
def terminalClock (N q t steps a b tpos tneg den B d : PTm n) : PTm n :=
  maximum (commonPhaseClock q t steps a b tpos tneg den B d)
    (maximum (finalBandClock N q (t+steps) a b tpos tneg den B d)
      (residualClock N q (t+steps) a b tpos tneg den B d))

def cost (q R C B d steps : PTm n) : PTm n :=
  two*PrincipalRegularizedCofinalTail.cost q R C B d*pred (unit steps)+
    PrincipalRegularizedCofinalTail.cost q R C B d+PrincipalRawResidualBand.cost q C B

private theorem scale_growth (d u : PTm n) :
    Γ ⊢[PRAAx] unit (d*succ u) ≐ unit (d*u)+bandLength d u := by
  have split : Γ ⊢[PRAAx] unit (d*succ u) ≐ unit d*unit (d*u) := by ipra_pow_eq using [unit]
  ipra_rw [split, Common.pos_of_one_le (unit_positive (Γ := Γ) d)]
  dsimp only [bandLength]
  ipra_ring

private theorem cutoff_congr (q K p a b tpos tneg den A z : PTm n) {M N : PTm n}
    (h : Γ ⊢[PRAAx] M ≐ N) :
    Γ ⊢[PRAAx] rawCorrected M q K p a b tpos tneg den A z ≐ rawCorrected N q K p a b tpos tneg den A z := by
  ipra_congr (rawCorrected (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7)
    (var 8) (var 9) (var 10) : PTm 11) with [h, .eqRefl _, .eqRefl _, .eqRefl _, .eqRefl _,
      .eqRefl _, .eqRefl _, .eqRefl _, .eqRefl _, .eqRefl _, .eqRefl _]

/-- For a quotient in the indicated final band we end at the exact
original cutoff, including its remainder modulo q. -/
theorem terminal_at_later (N q t steps K p a b tpos tneg den R d A z C B : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hb : Γ ⊢[PRAAx] le one b) (hab : Γ ⊢[PRAAx] le b (d*a))
    (hd : Γ ⊢[PRAAx] le one den) (hR : Γ ⊢[PRAAx] bounded (ComplexPhase.coefficient tpos tneg den) R one)
    (hRs : Γ ⊢[PRAAx] le R (cutoff q d t)) (hB : Γ ⊢[PRAAx] le (num 10*B) (cutoff q d t))
    (hC : Γ ⊢[PRAAx] bounded (regularizingFactor A z) C one)
    (hs : Γ ⊢[PRAAx] bounded (coordinate a b tpos tneg den) B one)
    (hA : Γ ⊢[PRAAx] le one A) (hz : Γ ⊢[PRAAx] z ≐ displacement A a b tpos tneg den)
    (h₁ : Γ ⊢[PRAAx] le (unit (d*(t+steps))) (quo N q))
    (h₂ : Γ ⊢[PRAAx] le (quo N q) (unit (d*succ (t+steps))))
    (hp : Γ ⊢[PRAAx] le (terminalClock N q t steps a b tpos tneg den B d) p)
    (hK : Γ ⊢[PRAAx] le (rawClock p b) K) :
    Γ ⊢[PRAAx] distanceBounded (rawCorrected N q K p a b tpos tneg den A z)
      (rawCorrected (cutoff q d t) q K p a b tpos tneg den A z)
      (cost q R C B d steps) (unit (t+steps)) := by
  let u := t+steps
  let J := unit (d*u)
  let H := cutoff q d u
  let M := alignedStop N q
  let L := finalWidth N q d u
  let r := rem N q
  let U := unit u
  let W := commonPhaseClock q t steps a b tpos tneg den B d
  let P := finalBandClock N q u a b tpos tneg den B d
  let Q := residualClock N q u a b tpos tneg den B d
  have pah : Γ ⊢[PRAAx] le W p := le_trans (maximum_left W (maximum P Q)) hp
  have pb : Γ ⊢[PRAAx] le P p := le_trans (maximum_left P Q) (le_trans (maximum_right W (maximum P Q)) hp)
  have pr : Γ ⊢[PRAAx] le Q p := le_trans (maximum_right P Q) (le_trans (maximum_right W (maximum P Q)) hp)
  have first := cofinal_at_later q t steps K p a b tpos tneg den R d A z C B hq hb hab hd hR hRs hB hC hs hA hz pah hK
  have onward : Γ ⊢[PRAAx] le (cutoff q d t) H := cutoff_monotone q d (le_add_right t steps)
  have hJ : Γ ⊢[PRAAx] le J H := by ipra_le! with [mul_le_mul_right J hq] using [H, cutoff, J]
  have eq : Γ ⊢[PRAAx] quo N q ≐ J+L := eq_add_of_le h₁
  have hLen : Γ ⊢[PRAAx] le L (bandLength d u) := by ipra_le! with [eq, scale_growth (Γ := Γ) d u, h₂]
  have band : Γ ⊢[PRAAx] le (q*L) (widthFactor q d*J) := by
    ipra_le! with [mul_le_mul_left q hLen] using [widthFactor, bandLength, J]
  have endBand : Γ ⊢[PRAAx] H+q*L ≐ M := by
    dsimp only [M, alignedStop, H, cutoff, J]
    ipra_rw [eq]
    ipra_ring
  have full := band_at_later q H L K p a b tpos tneg den R d u (widthFactor q d) A z C B
    hq hb hab hd hR (le_trans hRs onward) hJ band hC (le_trans hB onward) hs hA hz pb hK
  have second := distance_congr (cutoff_congr q K p a b tpos tneg den A z endBand)
    (.eqRefl _) (.eqRefl _) (.eqRefl _) full
  have endstep := mul_le_mul_left q h₁
  have decomp := div_mod_at (x := N) (Common.pos_of_one_le hq)
  have last := residual_at_later q M r K p a b tpos tneg den d u A z C B hq (le_of_lt decomp.andE₂)
    (le_trans hJ endstep) hd hb hab (le_trans (le_trans hB onward) endstep) hs hC hA hz pr hK
  have third := distance_congr (cutoff_congr q K p a b tpos tneg den A z decomp.andE₁.eqSymm)
    (.eqRefl _) (.eqRefl _) (.eqRefl _) last
  have hU : Γ ⊢[PRAAx] le one U := unit_positive u
  refine distance_congr (.eqRefl _) (.eqRefl _) ?_ (.eqRefl _)
    (distance_triangle_same _ _ _ _ _ _ hU third (distance_triangle_same _ _ _ _ _ _ hU second first))
  unfold cost PrincipalRegularizedCofinalTail.cost
  ipra_ring

/-- The last full geometric scale preceding a positive terminal
quotient, except that the supplied starting scale is always allowed. -/
def stepsTo (N q d t : PTm n) : PTm n :=
  monus (quo (pred (binaryLength (quo N q))) d) t

private theorem previous_length (M : PTm n) (hM : Γ ⊢[PRAAx] le one M) :
    Γ ⊢[PRAAx] le (unit (pred (binaryLength M))) M := by
  let ell := binaryLength M
  ipra_rcases zero_or_succ ell as e | e with [hM]
  · have eq : ((ell ≐ zero) :: Γ) ⊢[PRAAx] unit (pred ell) ≐ one := by ipra_rw [e, pred_zero, pw_zero]
    ipra_le! with [eq, hM]
  · exact (le_total M (unit (pred ell))).orE
      (.botE _ (.impE (binary_length_minimal M (pred ell) (Common.pred_lt e)).wk Prf.hyp0)) Prf.hyp0

theorem final_band (N q d t : PTm n) (hq : Γ ⊢[PRAAx] le one q) (hd : Γ ⊢[PRAAx] le one d)
    (hN : Γ ⊢[PRAAx] le (cutoff q d t) N) :
    let u := t+stepsTo N q d t
    Γ ⊢[PRAAx] le (unit (d*u)) (quo N q) ⋏ le (quo N q) (unit (d*succ u)) := by
  let M := quo N q
  let ell := binaryLength M
  let J := quo (pred ell) d
  let u := maximum t J
  have hq' := Common.pos_of_one_le hq
  have hd' := Common.pos_of_one_le hd
  have start : Γ ⊢[PRAAx] le (unit (d*t)) M := Division.le_quo_of_mul_le hq' hN
  have hM := le_trans (unit_positive (Γ := Γ) (d*t)) start
  have upto : Γ ⊢[PRAAx] le (d*J) (pred ell) := Division.mul_quo_le hd'
  have atJ : Γ ⊢[PRAAx] le (unit (d*J)) M :=
    le_trans (GaussianExponentialReference.unit_monotone upto) (previous_length M hM)
  have lower : Γ ⊢[PRAAx] le (unit (d*u)) M := by
    ipra_rcases le_total t J as h | h with [atJ, start]
    · ipra_rw [(eq_add_of_le h).eqSymm]
      exact atJ
    · ipra_rw [(congrAdd (.eqRefl t) h).eqTrans (add_zero t)]
      exact start
  have grows : Γ ⊢[PRAAx] le ell (d*succ J) := by
    ipra_rcases zero_or_succ ell as e | e
    · ipra_le! with [e]
    · exact le_congr e.eqSymm (.eqRefl _) (Division.lt_mul_succ_quo hd'.wk)
  exact .andI lower (le_trans (binary_length_correct M).andE₁ (by
    ipra_pow_le with [grows, mul_le_mul_left d (Order.succ_le_succ (maximum_right (Γ := Γ) t J))]
      using [unit, stepsTo, maximum, J, ell, M]))

/-- The original terminal cutoff need not be aligned to the period or
to a geometric scale. Both the number of bands and the observations'
common precision are primitive-recursive terms. -/
theorem terminal (N q t a b tpos tneg den R d A z C B : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hb : Γ ⊢[PRAAx] le one b) (hab : Γ ⊢[PRAAx] le b (d*a))
    (hd : Γ ⊢[PRAAx] le one den) (hd' : Γ ⊢[PRAAx] le one d)
    (hR : Γ ⊢[PRAAx] bounded (ComplexPhase.coefficient tpos tneg den) R one)
    (hRs : Γ ⊢[PRAAx] le R (cutoff q d t)) (hB : Γ ⊢[PRAAx] le (num 10*B) (cutoff q d t))
    (hC : Γ ⊢[PRAAx] bounded (regularizingFactor A z) C one)
    (hs : Γ ⊢[PRAAx] bounded (coordinate a b tpos tneg den) B one)
    (hA : Γ ⊢[PRAAx] le one A) (hz : Γ ⊢[PRAAx] z ≐ displacement A a b tpos tneg den)
    (hN : Γ ⊢[PRAAx] le (cutoff q d t) N) :
    let steps := stepsTo N q d t
    let p := terminalClock N q t steps a b tpos tneg den B d
    let K := rawClock p b
    Γ ⊢[PRAAx] distanceBounded (rawCorrected N q K p a b tpos tneg den A z)
      (rawCorrected (cutoff q d t) q K p a b tpos tneg den A z)
      (cost q R C B d steps) (unit (t+steps)) := by
  have h := final_band N q d t hq hd' hN
  exact terminal_at_later N q t (stepsTo N q d t) _ _ a b tpos tneg den R d A z C B
    hq hb hab hd hR hRs hB hC hs hA hz h.andE₁ h.andE₂ (le_refl _) (le_refl _)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalRawTerminalCutoff
