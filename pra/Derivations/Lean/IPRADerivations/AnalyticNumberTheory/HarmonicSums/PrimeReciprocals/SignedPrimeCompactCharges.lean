import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeLevelCanonical

/-! # Exact charges using only the normalized step determinants

Taking a quotient of the two calibrated determinants gives the same
rational code after cancelling the initial forms. In particular the
same signed row works before and after choosing identity forms. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SignedWeightedColumns (pack packed_at)
open PolynomialBisection (zle_congr zle_refl)
open RationalArithmetic (multiply subst_multiply)
open RationalDivision (divide divide_rationalEq_congr)
open RationalLiftChainExchange (detBody)
open RationalPrimeValuation (nonzero value subst_value)
open RationalPulledMetric (relative_scaled)

variable {Γ : List (Fm PTm 1)} {v m S N : PTm 1} {R : ZB} {read test : Fm PTm 2}

theorem LevelModel.step_ratio {n : ℕ} {Δ : List (Fm PTm n)} (X Y : LevelModel) {i x y : PTm n}
    (hx : Δ ⊢[PRAAx] nonzero (inst2 (detBody X.B X.d) i x))
    (hy : Δ ⊢[PRAAx] nonzero (inst2 (detBody Y.B Y.d) i y))
    (reg : Δ ⊢[PRAAx] nonzero (inst2 Y.fiber.diagram.D i y)) :
    Δ ⊢[PRAAx] divide (inst2 X.fiber.diagram.D i x) (inst2 Y.fiber.diagram.D i y) ≐
      divide (inst2 X.step i x) (inst2 Y.step i y) :=
  divide_rationalEq_congr reg (relative_scaled X.A X.S X.q hx) (relative_scaled Y.A Y.S Y.q hy)

namespace LiftComparison

variable (W : LiftComparison) (X Y : LevelModel)

def compactAmount (S : PTm 1) : ZT 3 :=
  let i : PTm 3 := var 0
  let x := inst2 X.step i (Syn.shift X.key)
  let y := inst2 Y.step i (Syn.shift Y.key)
  let h := inst2 W.L.factor i (Syn.shift (Syn.shift W.u))
  Neg.neg (ZT.ofNat (Syn.shift (Syn.shift S))*value (var 1) (multiply (divide x y) h))

def compactRows (S : PTm 1) : ZB := pack (W.compactAmount X Y S)

theorem canonical_rows (S : PTm 1) :
    W.compactRows X.canonical Y.canonical S = W.compactRows X Y S := rfl

private theorem shifted_pair :
    Syn.shift (pairT (var 0 : PTm 2) (var 1)) = pairT (var 1) (var 2) := by
  simp only [Syn.shift,subst_pairT,Syn.subst_var]
  rfl

theorem charged_of_compact (S : PTm 1)
    (h : Γ ⊢[PRAAx] X.directLevels Y v m N read test) :
    Γ ⊢[PRAAx] W.chargedLevels X Y (W.compactRows X Y S) v m S N read test := by
  dsimp only [chargedLevels]
  ipra_enter [hi,hp]
  have t := (h.allOpen.wk.wk.impE hi).impE hp
  ipra_rcases t as ⟨hx,hy,same,cmp,data,live⟩
  refine .andI hx (.andI hy (.andI same (.andI cmp (.andI data
    (.andI live.andE₁ (.andI live.andE₂ (.allI (.impI ?_))))))))
  rw [shifted_pair]
  have eq := X.step_ratio Y ((X.initial_regular hx).allOpen.wk.impE Prf.hyp0)
    ((Y.initial_regular hy).allOpen.wk.impE Prf.hyp0) (live.andE₂.allOpen.wk.impE Prf.hyp0)
  ipra_rw [eq] using [ZT.subst_neg,ZT.subst_mul,subst_value,subst_multiply]
  exact zle_congr (ZT.toZ_eq (packed_at (W.compactAmount X Y S))) rfl (zle_refl _)

theorem compact_rows_le (h : Γ ⊢[PRAAx] W.chargedLevels X Y R v m S N read test) :
    Γ ⊢[PRAAx] rowBound (W.compactRows X Y S) R m N := by
  unfold rowBound
  ipra_enter [hi,hp]
  have t := (h.allOpen.wk.wk.impE hi).impE hp
  ipra_rcases t as ⟨hx,hy,_,_,_,charge⟩
  refine .allI (.impI ?_)
  have e := charge.andE₂.andE₂.allOpen.wk.impE Prf.hyp0
  rw [shifted_pair] at e
  have eq := X.step_ratio Y ((X.initial_regular hx).allOpen.wk.impE Prf.hyp0)
    ((Y.initial_regular hy).allOpen.wk.impE Prf.hyp0) (charge.andE₂.andE₁.allOpen.wk.impE Prf.hyp0)
  ipra_rw [eq] at e using [ZT.subst_neg,ZT.subst_mul,subst_value,subst_multiply]
  exact zle_congr (ZT.toZ_eq (packed_at (W.compactAmount X Y S))).symm rfl e

#print axioms LevelModel.step_ratio
#print axioms canonical_rows
#print axioms charged_of_compact
#print axioms compact_rows_le

end LiftComparison
end LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight
