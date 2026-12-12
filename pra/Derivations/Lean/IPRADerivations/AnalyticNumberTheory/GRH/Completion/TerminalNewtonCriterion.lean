import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNewtonSecant

/-! A table of coefficient comparisons sufficient for the local
tests. Only positive widths have to be checked. The witness H
can select a different coefficient for each segment and prime. -/

set_option autoImplicit false
set_option maxHeartbeats 640000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNewtonCriterion

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.SumTactics (inst2_mul)
open PolynomialBisection (zle_congr)
open Primes (prime)
open Products (fact)
open RationalGaussianEmbedding (scalarOne subst_scalarOne)
open RationalPrimeValuation (nonzero value subst_nonzero subst_value)
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)
open TerminalEmbeddingCost (lift)
open TerminalEmbeddingMean (rows)
open TerminalGainFold (weighted)
open TerminalNewtonGrid (vertices read prices)
open TerminalNewtonPath (walk ordered)
open TerminalNewtonSecant (amount at_coefficient)
open TerminalNewtonSum (width width_at slope drop drop_at)
open TerminalNewtonTrace (slopes height height_at)
open private transport from IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNewtonTrace
open private read_lift from IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalEmbeddingCost
open private one_value from IPRADerivations.Analysis.RationalArithmetic.Representations.RationalPrimeValuation

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem interval (P m : PTm 1) (p i x : PTm n) :
    Γ ⊢[PRAAx] inst2 (width (vertices P m)) i (pairT p x) ≐
      monus (walk (scalarAt P x) p (scalarAt m x) (succ i))
        (walk (scalarAt P x) p (scalarAt m x) i) := by
  rw [width_at]
  exact congrMonus (read _ _ _ _ _) (read _ _ _ _ _)

private theorem unweight (B : PTm 2) (H : ZB) (L : PTm 1) (i y : PTm n) :
    Γ ⊢[PRAAx] ZT.eq ((slope B H L).val i y)
      (ZT.ofNat (quo (fact (scalarAt L y)) (inst2 (width B) i y))*
        (H.val i y-H.val (succ i) y)) := by
  have coef : inst2 (quo (fact (scalarAt L (var 1))) (width B)) i y =
      quo (fact (scalarAt L y)) (inst2 (width B) i y) := by
    simp only [inst2,quo,fact,subst_ap2,subst_scalarAt,Syn.subst_var,Matrix.cons_val_one,
      Matrix.cons_val_zero,PTm.subst_zero]
  apply ZT.derive
  simp only [TerminalNewtonSum.slope,TerminalGainFold.weighted,ZT.toZ_mul,ZT.toZ_ofNat,← ZT.toZ_eq (drop_at (Γ := Γ) H i y)]
  simp only [ZB.toZ_val,inst2_mul,coef,Q.mk_mul,map_mul]
  ring

theorem value_at (P L m : PTm 1) (p i x : PTm n) :
    Γ ⊢[PRAAx] ZT.eq ((slopes P L (vertices P m)).val i (pairT p x))
      (amount (scalarAt P x) p (scalarAt L x)
        (walk (scalarAt P x) p (scalarAt m x) i)
        (walk (scalarAt P x) p (scalarAt m x) (succ i))) := by
  have first := transport (Γ := Γ) (fst_pair p x)
    (entry_congr (read_lift P p x) (read P m p i x))
  have last := transport (Γ := Γ) (fst_pair p x)
    (entry_congr (read_lift P p x) (read P m p (succ i) x))
  have div : Γ ⊢[PRAAx] quo (fact (scalarAt (lift L) (pairT p x)))
      (inst2 (width (vertices P m)) i (pairT p x)) ≐
      quo (fact (scalarAt L x)) (monus (walk (scalarAt P x) p (scalarAt m x) (succ i))
        (walk (scalarAt P x) p (scalarAt m x) i)) := by
    ipra_congr (quo (fact (var 0)) (var 1) : PTm 2)
      with [read_lift L p x,interval P m p i x] using [fact,quo]
  apply ZT.derive
  unfold slopes amount
  rw [ZT.toZ_eq (unweight _ _ _ _ _)]
  simp only [ZT.toZ_mul,ZT.toZ_sub,height_at,ZT.toZ_eq first,ZT.toZ_eq last,
    ZT.toZ_ofNat,natEq div]

def condition (P p L m i h : PTm n) (K E : ZT n) :=
  let j := walk P p m i
  lt j h ⋏ le h m ⋏ nonzero (entry P h) ⋏
    zle (ZT.ofNat (monus h j)*(K-E)) (ZT.ofNat (fact L)*(value p (entry P j)-value p (entry P h)))

theorem at_slot (P L m : PTm 1) (p i h x : PTm n) (K E : ZT n)
    (hp : Γ ⊢[PRAAx] prime p) (hi : Γ ⊢[PRAAx] lt i (scalarAt m x))
    (h0 : Γ ⊢[PRAAx] nonzero (entry (scalarAt P x) zero))
    (hm : Γ ⊢[PRAAx] entry (scalarAt P x) (scalarAt m x) ≐ scalarOne)
    (hL : Γ ⊢[PRAAx] le (scalarAt m x) (scalarAt L x))
    (hw : Γ ⊢[PRAAx] le one (inst2 (width (vertices P m)) i (pairT p x)))
    (test : Γ ⊢[PRAAx] condition (scalarAt P x) p (scalarAt L x) (scalarAt m x) i h K E) :
    Γ ⊢[PRAAx] zle K ((slopes P L (vertices P m)).val i (pairT p x)+E) := by
  have top := (one_value _ hp).andE₁
  ipra_rw [← hm] at top using [subst_nonzero]
  have hk := (ordered _ p _ i hi h0 top).andE₂
  dsimp only [condition] at test
  ipra_rcases test as ⟨hj,hh,hn,c⟩
  have result := at_coefficient _ _ _ _ i h K E
    (le_congr (.eqRefl _) (interval P m p i x) hw) (le_trans hk hL) hj hh hn c
  exact zle_congr rfl (by rw [ZT.toZ_add,ZT.toZ_add,ZT.toZ_eq (value_at P L m p i x)]) result

def samples (P L m : PTm 1) (H : PTm 2) (E : ZB) (p x : PTm n) (K : ZT n) : Fm PTm n :=
  let y := pairT (Syn.shift p) (Syn.shift x)
  .all (lt (var 0) (scalarAt m (Syn.shift x)) ⟶
    le one (inst2 (width (vertices P m)) (var 0) y) ⟶
      condition (scalarAt P (Syn.shift x)) (Syn.shift p) (scalarAt L (Syn.shift x))
        (scalarAt m (Syn.shift x)) (var 0) (inst2 H (var 0) y)
        (K.subst fun i => var i.succ) (E.val (var 0) y))

theorem tested (P L m : PTm 1) (H : PTm 2) (E : ZB) (p x : PTm n) (K : ZT n)
    (hp : Γ ⊢[PRAAx] prime p)
    (h0 : Γ ⊢[PRAAx] nonzero (entry (scalarAt P x) zero))
    (hm : Γ ⊢[PRAAx] entry (scalarAt P x) (scalarAt m x) ≐ scalarOne)
    (hL : Γ ⊢[PRAAx] le (scalarAt m x) (scalarAt L x))
    (h : Γ ⊢[PRAAx] samples P L m H E p x K) :
    Γ ⊢[PRAAx] rows (slopes P L (vertices P m)) E (width (vertices P m))
      (scalarAt m x) (pairT p x) K := by
  unfold rows
  ipra_enter [hi,hw] with [hp,h0,hm,hL] using
    [Fermat.subst_prime,subst_nonzero,subst_scalarOne,subst_scalarAt,subst_entry,subst_pairT]
  ipra_scope i sh Δ shifting [p,x]
  exact at_slot P L m p' i (inst2 H i (pairT p' x')) x' _ _ hp hi h0 hm hL hw
    ((h.allOpen.wk.wk.impE hi).impE hw)

def table (P L m : PTm 1) (H : PTm 2) (a E : ZB) (N x : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift N) ⟶ prime (var 0) ⟶
    samples P L m H E (var 0) (Syn.shift x)
      (ZT.ofNat (fact (scalarAt L (Syn.shift x)))*a.val (var 0) (Syn.shift x)))

theorem sufficient (P L m : PTm 1) (H : PTm 2) (a E : ZB) (N x : PTm n)
    (h0 : Γ ⊢[PRAAx] nonzero (entry (scalarAt P x) zero))
    (hm : Γ ⊢[PRAAx] entry (scalarAt P x) (scalarAt m x) ≐ scalarOne)
    (hL : Γ ⊢[PRAAx] le (scalarAt m x) (scalarAt L x))
    (h : Γ ⊢[PRAAx] table P L m H a E N x) :
    Γ ⊢[PRAAx] prices P L m a E N x := by
  dsimp only [prices]
  ipra_enter [hi,hp] with [h0,hm,hL] using
    [subst_nonzero,subst_scalarOne,subst_scalarAt,subst_entry]
  exact tested P L m H E _ _ _ hp h0 hm hL ((h.allOpen.wk.wk.impE hi).impE hp)

#print axioms sufficient

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNewtonCriterion
