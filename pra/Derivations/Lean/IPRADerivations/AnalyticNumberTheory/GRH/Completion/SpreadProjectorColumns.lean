import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadProjectorGram
import IPRADerivations.Foundations.SignedSumScale

/-! Read the real Frobenius product one translated column at a time.
Each projector coefficient is fixed throughout the inner Gram sum
and both channels use the same column order. -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadProjectorGram

open_ipra
open LeanProofs.IPRA.Foundations.SignedSumScale (sum_scale)
open FiniteGramEnergy (entry)
open SpreadGramEntries (Coordinates channel)
open SpreadGramExchange (row row_entry row_sum)
open LeanProofs.IPRA.Analysis.SpreadSignedCauchy (dot product product_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def weighted (p : ZB) (f : ZB3) : ZB3 :=
  let y : PTm 3 := var 2
  let a := p.val (var 0) y * entry f (var 0) (var 1) (sndT y)
  ⟨a.pos,a.neg⟩

theorem weighted_at (p : ZB) (f : ZB3) (i j y : PTm n) :
    entry (weighted p f) i j y = p.val i y * entry f i j (sndT y) := by
  change ZT.subst ![i,j,y] (p.val (var 0) (var 2) * entry f (var 0) (var 1) (sndT (var 2))) = _
  rw [ZT.subst_mul]
  simp only [entry,ZB.val,ZT.subst,subst_inst2,subst_inst3,subst_sndT]
  rfl

theorem summand (p : ZB) (f : ZB3) (i j N y : PTm n) :
    ZT.toZ Γ ((row (weighted p f)).val j (pairT i (pairT N y))) =
      ZT.toZ Γ (p.val i (pairT N y) * (row f).val j (pairT i y)) := by
  rw [row_entry,weighted_at,ZT.toZ_mul,ZT.toZ_mul,row_entry]
  refine congrArg (ZT.toZ Γ (p.val i (pairT N y)) * ·) ?_
  simp only [entry,ZT.toZ]
  rw [natEq (congrInst3 f.pos (.eqRefl i) (.eqRefl j) (snd_pair N y)),
      natEq (congrInst3 f.neg (.eqRefl i) (.eqRefl j) (snd_pair N y))]

theorem line (p : ZB) (f : ZB3) (i N y : PTm n) :
    ZT.toZ Γ ((product p f.rows).val i (pairT N y)) =
      ZT.toZ Γ ((weighted p f).rows.val i (pairT N (pairT N y))) := by
  rw [product_at,ZT.toZ_mul,row_sum,row_sum]
  symm
  apply sum_scale
  ipra_enter [_hj] using [ZB.val,ZT.subst]
  exact ZT.derive (summand _ _ _ _ _ _)

theorem exchange (p : ZB) (f : ZB3) (M N y : PTm n) :
    ZT.toZ Γ ((product p f.rows).sum M (pairT N y)) =
      ZT.toZ Γ ((weighted p f).cols.sum N (pairT M (pairT N y))) := by
  rw [← ZB3.toZ_fubini]
  apply ZB.toZ_sum_congr
  ipra_enter [_hi]
  exact ZT.derive (line _ _ _ _ _)

def columns (P : Projector) (X : Coordinates) :=
  (weighted P.re (channel X false false)).cols + (weighted P.im (channel X false true)).cols

def inputs (L N x : PTm n) := pairT (L*L) (parameter L N x)
ipra_subst inputs

theorem by_column (P : Projector) (X : Coordinates) (L N x : PTm n) :
    ZT.toZ Γ (realFrobenius P X L N x) = ZT.toZ Γ ((columns P X).sum N (inputs L N x)) := by
  unfold realFrobenius dot columns inputs parameter
  rw [ZT.toZ_add,ZB.toZ_sum_add,exchange,exchange]

#print axioms by_column

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadProjectorGram
