import IPRADerivations.Combinatorics.WeightedTests.SpreadReversePayment
import IPRADerivations.Combinatorics.WeightedTests.SpreadMassSeries

/-! # Product of frame comparisons over a rank interval

Each row is first lowered to the common exponent f k. Multiplying the
rows keeps the two segments separate, so zero factors are allowed. -/

set_option autoImplicit false
set_option maxHeartbeats 620000

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadMassStep (cost subst_cost)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadBesselFactorials
  (series body body_at subst_series)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def frameRow (A B : PTm 2) (x P Q b f j : PTm n) :=
  le (inst2 A j x*pw P (f*succ j)*pw (fact j) f)
    (inst2 B j x*(pw Q (f*succ j)*(num 8*pw b f)))

def frameRows (A B : PTm 2) (x P Q b k f s : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift s) ⟶ frameRow A B (Syn.shift x) (Syn.shift P)
    (Syn.shift Q) (Syn.shift b) (Syn.shift f) (Syn.shift k+var 0))

def segment (A : PTm 2) (x k s : PTm n) := ap2 (prodF (offB A)) s (pairT k x)

ipra_subst frameRow [fact]
ipra_subst frameRows [Syn.subst_shift,Syn.shift_subst]
ipra_subst segment

theorem segment_succ (A : PTm 2) (x k s : PTm n) :
    Γ ⊢[PRAAx] segment A x k (succ s) ≐ segment A x k s*inst2 A (k+s) x :=
  (prod_succ (offB A) s (pairT k x)).eqTrans (congrMul (.eqRefl _) (inst2_offB_pair _ _ _ _))

private theorem frame_increment (A B : PTm 2) (x P Q k f s : PTm n)
    (ih : Γ ⊢[PRAAx] le (segment A x k s*pw P s*pw (series k s) f)
      (segment B x k s*pw Q s))
    (row : Γ ⊢[PRAAx] le (inst2 A (k+s) x*P*pw (fact (k+s)) f) (inst2 B (k+s) x*Q)) :
    Γ ⊢[PRAAx] le (segment A x k (succ s)*pw P (succ s)*pw (series k (succ s)) f)
      (segment B x k (succ s)*pw Q (succ s)) := by
  have e : Γ ⊢[PRAAx] series k (succ s) ≐ series k s*fact (k+s) :=
    (prod_succ body s k).eqTrans (congrMul (.eqRefl _) (body_at k s))
  ipra_rw [segment_succ,segment_succ,e,pw_succ,pw_succ,pw_mul_bases] using [subst_series]
  exact le_congr (by ipra_ring) (by ipra_ring) (Common.mul_le_mul ih row)

theorem frame_product (A B : PTm 2) (x P Q b k f m s : PTm n)
    (hp : Γ ⊢[PRAAx] le one P) (hq : Γ ⊢[PRAAx] le Q (num 16*P))
    (hf : Γ ⊢[PRAAx] le one f) (hs : Γ ⊢[PRAAx] le s m)
    (h : Γ ⊢[PRAAx] frameRows A B x P Q b k f s) :
    Γ ⊢[PRAAx] le (segment A x k s*pw (pw P (f*k)) s*pw (series k s) f)
      (segment B x k s*pw (pw Q (f*k)*(cost f m*pw b f)) s) := by
  ipra_binduct_upto s using [subst_segment,subst_series,subst_cost]
  · unfold segment series
    ipra_rw* [prod_zero,pw_zero,pw_base_one]
    ipra_le!
  · ipra_step [ih,hi] with [hp,hq,hf,hs] using [subst_segment,subst_series,subst_cost]
    have row := reverse_column _ _ _ _ _ _ _ _ _ hp hq hf (lt_of_lt_of_le hi hs)
      (h.allOpen.wk2.impE hi)
    exact frame_increment A B _ _ _ _ _ _ ih row

#print axioms frame_product

end LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers
