import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Products.TerminalPrimeGainTranspose
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Products.TerminalPrimeWeightSupport

/-! The weighted gain of the literal valuation rows is the sum of
the two original place families, with the prime summed first. -/

set_option autoImplicit false
set_option maxHeartbeats 550000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalOriginalGainTranspose

open_ipra
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalOriginalPrimeGainSum (aBody totalBody data subst_data gainNumerator)
open TerminalPrimeGainTranspose (placeFirst row_sum exchange)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def gainData (s : SourceData) (p y : PTm n) :=
  data (scalarAt s.twist y) p (scalarAt s.conductor y) (scalarAt s.places y)
    (scalarAt s.near y) (scalarAt s.far y) (scalarAt s.base y)

private def aData (s : SourceData) (p y : PTm n) :=
  pairT (gainData s p y) (pairT (scalarAt s.modulus y) (scalarAt s.near y*scalarAt s.base y))

private def aParameters (s : SourceData) : PTm 2 := aData s (var 0) (var 1)
private def totalParameters (s : SourceData) : PTm 2 := gainData s (var 0) (var 1)

private theorem a_at (s : SourceData) (p y : PTm n) :
    inst2 (aParameters s) p y = aData s p y := by
  simp only [aParameters,aData,gainData,inst2,subst_pairT,subst_data,subst_scalarAt,
    PTm.subst_mul,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]

private theorem total_at (s : SourceData) (p y : PTm n) :
    inst2 (totalParameters s) p y = gainData s p y := by
  simp only [totalParameters,gainData,inst2,subst_data,subst_scalarAt,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]

def classOne (s : SourceData) (w : PTm 2) (N y : PTm n) :=
  placeFirst aBody (aParameters s) w N (scalarAt s.conductor y) y

def allUnits (s : SourceData) (w : PTm 2) (N y : PTm n) :=
  placeFirst totalBody (totalParameters s) w N (scalarAt s.conductor y) y

/-- The exact two place sums at the literal exponent denominator.
The weight can use any independent prime-log observation. -/
theorem transpose (s : SourceData) (w : PTm 2) (N y : PTm n) :
    let F := scalarAt s.baseLogDen y
    let m := scalarAt s.lifts y
    let k := scalarAt s.rank y
    Γ ⊢[PRAAx] ap2 (sumF (s.signed.pos*w)) N y ≐ (F*F)*m*(classOne s w N y+k*allUnits s w N y) := by
  intro F m k
  let Q := scalarAt s.conductor y
  let a := oB (TerminalPrimeGainTranspose.matrix aBody (aParameters s) w)
  let b := oB (TerminalPrimeGainTranspose.matrix totalBody (totalParameters s) w)
  have rows : Γ ⊢[PRAAx] ap2 (sumF (s.signed.pos*w)) N y ≐ (F*F)*m*
      (ap2 (sumF a) N (pairT Q y)+k*ap2 (sumF b) N (pairT Q y)) := by
    ipra_sum_lin on N [_inside] using [Q,F,m,k,subst_scalarAt]
    let y' := Syn.shift y
    let Δ := lt (var 0) (Syn.shift N)::Γ.map Fm.shift
    have first := row_sum (Γ := Δ) aBody (aParameters s) w (var 0) (scalarAt s.conductor y') y'
    have total := row_sum (Γ := Δ) totalBody (totalParameters s) w (var 0) (scalarAt s.conductor y') y'
    rw [a_at] at first
    rw [total_at] at total
    dsimp only [a,b]
    rw [s.gain_at]
    ipra_rw [first,total]
    dsimp only [gainNumerator,aData,gainData,y',Syn.shift]
    ipra_ring
  exact rows.eqTrans (congrMul (.eqRefl _) (congrAdd (exchange aBody (aParameters s) w N Q y)
    (congrMul (.eqRefl _) (exchange totalBody (totalParameters s) w N Q y))))

/-- The actual supported positive weight at the exception-inclusive
cutoff gives the same place sums at the far cutoff. -/
theorem supported_transpose (s : SourceData) (w : PTm 2) (N y : PTm n)
    (hQ : Γ ⊢[PRAAx] le one (scalarAt s.conductor y))
    (hx : Γ ⊢[PRAAx] le one (scalarAt s.near y))
    (hN : Γ ⊢[PRAAx] le (scalarAt s.near y) (scalarAt s.far y))
    (hb : Γ ⊢[PRAAx] le one (scalarAt s.base y))
    (div : Γ ⊢[PRAAx] dvd (scalarAt s.conductor y*scalarAt s.far y) (scalarAt s.base y))
    (inside : Γ ⊢[PRAAx] le (scalarAt s.far y) N) :
    let F := scalarAt s.baseLogDen y
    let m := scalarAt s.lifts y
    let k := scalarAt s.rank y
    let X := scalarAt s.far y
    Γ ⊢[PRAAx] ap2 (sumF (s.signed.pos*TerminalPrimeWeightSupport.column s w)) N y ≐
      (F*F)*m*(classOne s w X y+k*allUnits s w X y) :=
  (TerminalPrimeWeightSupport.positive_prefix s w N y hQ hx hN hb div inside).eqTrans
    (transpose s w (scalarAt s.far y) y)

#print axioms supported_transpose

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalOriginalGainTranspose
