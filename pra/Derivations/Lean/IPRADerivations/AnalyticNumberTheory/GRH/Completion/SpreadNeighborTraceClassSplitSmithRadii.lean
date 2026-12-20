import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithUnitCount

/-! The two integral coefficients in the quadratic order have
different search radii. Use the integer part of (c-1)/18 for
the second coefficient, including the case when it is zero. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 6500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith

open_ipra exports
open LeanProofs.IPRA.Analysis
open GaussianMatrixTransport (subst_clearMap)
open SpreadMatrixTrace (subst_same)
open SpreadNeighborSplitChart (halfRank residual)
open SpreadNeighborSplitWeak (modulus)
open SpreadCodedKroneckerDeterminant (integerCells subst_integerCells)
open SpreadCodedCyclotomicGramInverse (ordinaryCycForm subst_iterForm)
open SpreadCodedTraceFamily (subst_matZero subst_okPull0 subst_okPull1)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open LeanProofs.IPRA.Foundations.FiniteSetExponential (pair_eta snd_lt)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A B c i j : PTm n}

def radiusA (c : PTm n) := pred (num 3*c)
def radiusB (c : PTm n) := quo (pred c) (num 18)

ipra_subst radiusA
ipra_subst radiusB [quo]
ipra_subst halfRank [modulus,phi,pw,subst_ap2]
theorem subst_residual {m : ℕ} (σ : Fin n → PTm m) (s e : PTm n) :
    Syn.subst σ (residual s e) = residual (Syn.subst σ s) (Syn.subst σ e) := by
  simp [SpreadNeighborSplitChart.residual,ordinaryCycForm,subst_iterForm,subst_pairT]

ipra_subst similitude [subst_same,subst_clearMap,subst_halfRank,subst_residual,
  subst_matZero,subst_okPull0,subst_okPull1]

theorem radius_a (h : Γ ⊢[PRAAx] lt i (num 3*c)) :
    Γ ⊢[PRAAx] le i (radiusA c) :=
  Common.le_of_lt_succ (lt_congr (.eqRefl _)
    (Common.pos_of_one_le (le_trans (Common.one_le_succ _) h)) h)

theorem radius_b (h : Γ ⊢[PRAAx] lt (num 18*j) c) :
    Γ ⊢[PRAAx] le j (radiusB c) := by
  have b := Common.le_of_lt_succ (lt_congr (.eqRefl _)
    (Common.pos_of_one_le (le_trans (Common.one_le_succ _) h)) h)
  have pos := Common.pos_of_one_le (by ipra_le! : Γ ⊢[PRAAx] le one (num 18 : PTm n))
  have e := pair_eta pos (pred c)
  have r := snd_lt pos (pred c)
  refine .orE (lt_or_le (radiusB c) j) ?_ Prf.hyp0
  have t : lt (radiusB c) j :: Γ ⊢[PRAAx] lt (radiusB c) j := Prf.hyp0
  exact le_lt_absurd _ b.wk (by ipra_le! with [e.wk,r.wk,t] using [radiusB])

theorem pair_inside (s e : PTm n) (hc : Γ ⊢[PRAAx] le one c)
    (a : Γ ⊢[PRAAx] integerCells A (halfRank s e))
    (b : Γ ⊢[PRAAx] integerCells B (halfRank s e))
    (h : Γ ⊢[PRAAx] similitude s e c A B) :
    Γ ⊢[PRAAx] inside (radiusA c) (halfRank s e) A ⋏ inside (radiusB c) (halfRank s e) B := by
  unfold inside insideRow
  refine .andI ?_ ?_ <;>
    ipra_enter [hi,hj] with [hc,a,b,h] using [subst_halfRank,subst_integerCells,
      subst_similitude,subst_magnitude,subst_radiusA,subst_radiusB]
  · exact radius_a (pair_box _ _ hc a b h hi hj).andE₁
  exact radius_b (pair_box _ _ hc a b h hi hj).andE₂

#print axioms radius_a
#print axioms radius_b
#print axioms pair_inside

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith
