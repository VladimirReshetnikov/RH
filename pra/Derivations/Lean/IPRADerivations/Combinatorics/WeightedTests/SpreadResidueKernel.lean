import IPRADerivations.Core.SumTactics
import IPRADerivations.Core.EvalTactics
import IPRADerivations.Foundations.SignedSums

/-! An integer substitute for a primitive additive character.
The q coordinates of a residue are q times its indicator minus
the all-ones vector. Their scalar product is q times the centered
test for equality. -/

set_option autoImplicit false
set_option maxHeartbeats 280000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadResidueKernel

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

def test (q a b : PTm n) : ZT n := ⟨q*eqb a b,one⟩

def spike : PTm 2 := eqb (var 1) (var 0)

theorem spike_at (i a : PTm n) : inst2 spike i a = eqb a i := by simp [spike,inst2]

theorem pair_at (i a b : PTm n) :
    Γ ⊢[PRAAx] inst2 (dB spike) i (pairT b a) ≐ eqb b i*eqb a i := by
  rw [inst2_dB,spike_at]
  exact congrMul (Common.congrEqb (fst_pair _ _) (.eqRefl _))
    (Common.congrEqb (snd_pair _ _) (.eqRefl _))

theorem spike_sum (a N : PTm n) (ha : Γ ⊢[PRAAx] lt a N) :
    Γ ⊢[PRAAx] ap2 (sumF spike) N a ≐ one := by
  have h := sum_delta (one : PTm 2) (x := zero) ha
  rw [show inst2 (one : PTm 2) a zero = one by simp [inst2]] at h
  refine Prf.eqTrans ?_ h
  apply sum_congr_bounded
  ipra_enter [_hi]
  rw [spike_at,inst2_dB]
  simp only [show ∀ (x y : PTm (n+1)), inst2 (one : PTm 2) x y = one by simp [inst2]]
  ipra_rw [fst_pair _ _]
  ipra_ring

def products (f : ZB) (N x q a b : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift N) ⟶ ZT.eq (f.val (var 0) (Syn.shift x))
    (test (Syn.shift q) (Syn.shift a) (var 0) * test (Syn.shift q) (Syn.shift b) (var 0)))

theorem expand (f : ZB) (N x q a b : PTm n)
    (h : Γ ⊢[PRAAx] products f N x q a b) :
    Γ ⊢[PRAAx] ap2 (sumF f.pos) N x + q*(ap2 (sumF spike) N a + ap2 (sumF spike) N b) ≐
      ap2 (sumF f.neg) N x + (q*q*ap2 (sumF (dB spike)) N (pairT b a) + N) := by
  ipra_sum_lin on N [hi]
  have e := ZT.toZ_eq (h.allOpen.wk.impE hi)
  rw [spike_at,spike_at]
  ipra_rw [pair_at (var 0) (Syn.shift a) (Syn.shift b)]
  apply deriveNat
  rw [ZB.toZ_val,ZT.toZ_mul] at e
  simp only [Syn.shift,test,ZT.toZ,Q.mk_add,Q.mk_mul,Q.mk_one,
    map_add,map_mul,map_one] at e ⊢
  linear_combination e

theorem dot (f : ZB) (x q a b : PTm n)
    (ha : Γ ⊢[PRAAx] lt a q) (hb : Γ ⊢[PRAAx] lt b q)
    (h : Γ ⊢[PRAAx] products f q x q a b) :
    ZT.toZ Γ (f.sum q x) = Groth.ι (Q.mk Γ q)*ZT.toZ Γ (test q a b) := by
  have p := sum_delta spike (x := a) hb
  rw [spike_at] at p
  have s := natEq (expand f q x q a b h)
  simp only [test,ZT.toZ,ZB.sum,Q.mk_add,Q.mk_mul,Q.mk_one,map_add,map_mul,map_one,
    natEq (spike_sum a q ha),natEq (spike_sum b q hb),natEq p] at s ⊢
  linear_combination s

#print axioms dot

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadResidueKernel
