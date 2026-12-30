import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnPairedExpansions
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnTracePrecision

/-! # Shifted product rows from finite trace approximations

Each pair of powers has its own trace difference. The second factor
always has positive exponent, including when the first is the identity.
The slot tests may choose their residue lists separately. -/

set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 28600

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular (field subst_field)
open RationalProjectedEnergy.Regular (shiftedProductRows shiftedProductAt subst_shiftedRows)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F V H : PTm 2}
  {q p d f a b A T A' T' i j N M : PTm n}

def traceDifference (F V H : PTm 2) (q p d f A T A' T' a b i j : PTm n) :=
  traceSlots F V H q p d f a b
    (testProduct q p d f a A T i j) (testProduct q p d f b A' T' i j)

def traceProductAt (F V H : PTm 2) (q p d f A T A' T' a b i M : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift M) ⟶
    traceDifference F V H (Syn.shift q) (Syn.shift p) (Syn.shift d) (Syn.shift f)
      (Syn.shift A) (Syn.shift T) (Syn.shift A') (Syn.shift T') (Syn.shift a) (Syn.shift b)
      (Syn.shift i) (var 0))

def traceProducts (F V H : PTm 2) (q p d f A T A' T' a b N M : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    traceProductAt F V H (Syn.shift q) (Syn.shift p) (Syn.shift d) (Syn.shift f)
      (Syn.shift A) (Syn.shift T) (Syn.shift A') (Syn.shift T') (Syn.shift a) (Syn.shift b)
      (var 0) (Syn.shift M))

ipra_subst traceDifference [subst_traceSlots,subst_testProduct]
ipra_subst traceProductAt [Syn.shift_subst,Syn.subst_shift,subst_traceDifference]
ipra_subst traceProducts [Syn.shift_subst,Syn.subst_shift,subst_traceProductAt]

theorem traceProducts_at (h : Γ ⊢[PRAAx] traceProducts F V H q p d f A T A' T' a b N M)
    (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j M) :
    Γ ⊢[PRAAx] traceDifference F V H q p d f A T A' T' a b i j := by
  ipra_elim h at i with [hi] using [traceProducts,subst_traceProductAt]
    at j with [hj] using [traceProductAt,subst_traceDifference]

theorem traceProduct_rows (hq : Γ ⊢[PRAAx] field q d) (hp : Γ ⊢[PRAAx] le two p)
    (h : Γ ⊢[PRAAx] traceProducts F V H q p d f A T A' T' a b N M) :
    Γ ⊢[PRAAx] shiftedProductRows q p d f (radicalGram q d) A T A' T' a b N M := by
  unfold shiftedProductRows shiftedProductAt
  ipra_enter [hi,hj] with [hq,hp,h] using [subst_field,subst_shiftedRows,subst_radicalGram,
    subst_traceProducts]
  exact shiftedRows_of_traceApproximations hq hp (traceProducts_at h hi hj)

#print axioms traceProducts_at
#print axioms traceProduct_rows

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily
