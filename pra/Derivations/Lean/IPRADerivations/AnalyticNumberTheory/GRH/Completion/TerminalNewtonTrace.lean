import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNewtonSum
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalEmbeddingCost

/-! Compute the signed heights from one monic coefficient table.
At each prime the subdivision may be different. The sum of the
horizontal lengths is the common degree, and the weighted sum
of the negative slopes reads the valuation of the constant term.
These two identities do not require proving the lower hull
condition. The local estimates on the slopes are separate. -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNewtonTrace

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open Primes (prime)
open Products (fact)
open RationalGaussianEmbedding (scalarOne)
open RationalPrimeValuation (value subst_value)
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)
open TerminalEmbeddingCost (lift)
open TerminalEmbeddingMean (packet rows total)
open TerminalNewtonSum (path width slope count)
open private read_lift from IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalEmbeddingCost
open private one_value from IPRADerivations.Analysis.RationalArithmetic.Representations.RationalPrimeValuation

variable {n : ℕ} {Γ : List (Fm PTm n)}

def height (P : PTm 1) (B : PTm 2) : ZB :=
  let h := value (fstT (var 1)) (entry (scalarAt (lift P) (var 1)) B)
  ⟨h.pos,h.neg⟩

def slopes (P L : PTm 1) (B : PTm 2) := slope B (height P B) (lift L)

theorem height_at (P : PTm 1) (B : PTm 2) (i y : PTm n) :
    (height P B).val i y =
      value (fstT y) (entry (scalarAt (lift P) y) (inst2 B i y)) := by
  change ZT.subst ![i,y] (value (fstT (var 1)) (entry (scalarAt (lift P) (var 1)) B)) = _
  simp only [subst_value,subst_fstT,subst_entry,subst_scalarAt,Syn.subst_var,Matrix.cons_val_one,Matrix.cons_val_zero,inst2]

private theorem transport {p p' x x' : PTm n} (hp : Γ ⊢[PRAAx] p ≐ p') (hx : Γ ⊢[PRAAx] x ≐ x') :
    Γ ⊢[PRAAx] ZT.eq (value p x) (value p' x') := by
  ipra_rw [hp,hx] using [ZT.subst_eq,subst_value]
  exact ZT.derive rfl

private theorem equal_endpoints (P : PTm 1) (B : PTm 2) (m y : PTm n) :
    Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift m) ⟶
      inst2 B (var 0) (Syn.shift y) ≐ inst2 B (succ (var 0)) (Syn.shift y) ⟶
      ZT.eq ((height P B).val (var 0) (Syn.shift y)) ((height P B).val (succ (var 0)) (Syn.shift y))) := by
  ipra_enter [_hi,h]
  rw [height_at,height_at]
  exact transport (.eqRefl _) (entry_congr (.eqRefl _) h)

theorem trace (P L : PTm 1) (B : PTm 2) (m p x : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le m (scalarAt L x))
    (monic : Γ ⊢[PRAAx] entry (scalarAt P x) m ≐ scalarOne)
    (h : Γ ⊢[PRAAx] path B m (pairT p x)) :
    Γ ⊢[PRAAx] ZT.eq (total (slopes P L B) (width B) m (pairT p x))
      (ZT.ofNat (fact (scalarAt L x))*value p (entry (scalarAt P x) zero)) := by
  have level := read_lift (Γ := Γ) L p x
  have scale : Γ ⊢[PRAAx] fact (scalarAt (lift L) (pairT p x)) ≐ fact (scalarAt L x) :=
    congrAp2 _ level (.eqRefl _)
  have sum := TerminalNewtonSum.trace B (height P B) (lift L) m (pairT p x)
    (le_congr (.eqRefl _) level.eqSymm hm) h (equal_endpoints _ _ _ _)
  have first := transport (Γ := Γ) (fst_pair p x)
    (entry_congr (read_lift P p x) h.andE₁)
  have last := transport (Γ := Γ) (fst_pair p x)
    ((entry_congr (read_lift P p x) h.andE₂.andE₁).eqTrans monic)
  apply ZT.derive
  unfold slopes
  simp only [ZT.toZ_eq sum,ZT.toZ_mul,ZT.toZ_sub,height_at,ZT.toZ_eq first,ZT.toZ_eq last,
    ZT.toZ_eq (one_value p hp).andE₂,ZT.toZ_ofNat,natEq scale,Q.mk_zero,map_zero]
  ring

theorem checked (P L : PTm 1) (B : PTm 2) (E : ZB) (m p x : PTm n) (g : ZT n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le m (scalarAt L x))
    (monic : Γ ⊢[PRAAx] entry (scalarAt P x) m ≐ scalarOne)
    (h : Γ ⊢[PRAAx] path B m (pairT p x))
    (prices : Γ ⊢[PRAAx] rows (slopes P L B) E (width B) m (pairT p x)
      (ZT.ofNat (fact (scalarAt L x))*g)) :
    Γ ⊢[PRAAx] packet (slopes P L B) E (width B)
      (entry (scalarAt P x) zero) (fact (scalarAt L x)) m p (pairT p x) g :=
  .andI (count B m _ h) (.andI (trace P L B m p x hp hm monic h) prices)

#print axioms trace
#print axioms checked

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNewtonTrace
