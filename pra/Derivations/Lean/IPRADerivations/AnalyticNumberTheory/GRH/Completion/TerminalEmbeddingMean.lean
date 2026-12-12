import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalCorrectedGain

/-! Average the local bounds over embeddings above a single prime.
A slot of weight zero may be unused. The remaining multiplicities
must sum to the field degree, and the weighted valuations must
equal the valuation of the actual rational norm at this prime. -/

set_option autoImplicit false
set_option maxHeartbeats 540000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalEmbeddingMean

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Probability.Independence (cm_pt)
open LeanProofs.IPRA.Probability.Lotus (cmB sum_const_mul)
open LeanProofs.IPRA.SumTactics (inst2_mul)
open PolynomialBisection (zle_congr)
open RationalPrimeValuation (value)
open TerminalGainFold (weighted)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def total (A : ZB) (w : PTm 2) (m y : PTm n) := (weighted A w).sum m y

def rows (A E : ZB) (w : PTm 2) (m y : PTm n) (K : ZT n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift m) ⟶ le one (inst2 w (var 0) (Syn.shift y)) ⟶
    zle (K.subst fun i => var i.succ)
      (A.val (var 0) (Syn.shift y)+E.val (var 0) (Syn.shift y)))

def packet (A E : ZB) (w : PTm 2) (q F m p y : PTm n) (g : ZT n) :=
  ap2 (sumF w) m y ≐ m ⋏
    ZT.eq (total A w m y) (ZT.ofNat F*value p q) ⋏
    rows A E w m y (ZT.ofNat F*g)

private def side (w a e : PTm 2) := mixB (cmB w) (addBody (a*w) (e*w))

private def args (k y : PTm n) := pairT (pairT k y) y

private theorem term (w a e : PTm 2) (i k y : PTm n) :
    Γ ⊢[PRAAx] inst2 (side w a e) i (args k y) ≐
      k*inst2 w i y + (inst2 a i y*inst2 w i y+inst2 e i y*inst2 w i y) := by
  refine (mix_at _ _ _ _ _).eqTrans (congrAdd (cm_pt _ _ _ _) ?_)
  rw [inst2_addBody,inst2_mul,inst2_mul]
  exact .eqRefl _

private theorem sum (w a e : PTm 2) (m k y : PTm n) :
    Γ ⊢[PRAAx] ap2 (sumF (side w a e)) m (args k y) ≐
      k*ap2 (sumF w) m y + (ap2 (sumF (a*w)) m y+ap2 (sumF (e*w)) m y) :=
  (sum_mix _ _ _ _ _).eqTrans (congrAdd (sum_const_mul _ _ _ _) (sum_add _ _ _ _))

private theorem row (K A E : ZT n) (w : PTm n)
    (h : Γ ⊢[PRAAx] le one w ⟶ zle K (A+E)) :
    Γ ⊢[PRAAx] le (K.pos*w + (A.neg*w+E.neg*w)) (K.neg*w + (A.pos*w+E.pos*w)) := by
  ipra_cases (zero_or_succ w) as [hz,hs] with [h]
  · ipra_rw [hz]
    exact le_congr (by ipra_ring) (by ipra_ring) (le_refl zero)
  · have cmp := h.impE (Order.zero_lt_of_eq_succ hs)
    change _ ⊢[PRAAx] le (K.pos+(A.neg+E.neg)) (A.pos+E.pos+K.neg) at cmp
    ipra_le 𝔞 w*sl cmp

theorem averaged (A E : ZB) (w : PTm 2) (m y : PTm n) (K : ZT n)
    (h : Γ ⊢[PRAAx] rows A E w m y K) :
    Γ ⊢[PRAAx] zle (ZT.ofNat (ap2 (sumF w) m y)*K) (total A w m y+total E w m y) := by
  have cmp : Γ ⊢[PRAAx] le
      (ap2 (sumF (side w A.neg E.neg)) m (args K.pos y))
      (ap2 (sumF (side w A.pos E.pos)) m (args K.neg y)) := by
    apply sum_le_params
    ipra_enter [hi] using [args,subst_pairT]
    ipra_scope i sh Δ shifting [y]
    exact le_congr (term w A.neg E.neg i (Syn.shift K.pos) y').eqSymm
      (term w A.pos E.pos i (Syn.shift K.neg) y').eqSymm
      (row _ _ _ _ (h.allOpen.wk.impE hi))
  have out := le_congr (sum _ _ _ _ _ _) (sum _ _ _ _ _ _) cmp
  apply zle_of_comb (sl out) ?_ (nn_sl out)
  simp only [sl_def,total,weighted,ZT.toZ_add,ZT.toZ_mul,ZT.toZ_ofNat,ZB.toZ_sum]
  simp only [ZT.toZ,Q.mk_mul,Q.mk_add,map_mul,map_add]
  ring

theorem local_bound (A E : ZB) (w : PTm 2) (q F m p y : PTm n) (g : ZT n)
    (h : Γ ⊢[PRAAx] packet A E w q F m p y g) :
    Γ ⊢[PRAAx] zle (-(ZT.ofNat (m*F)*value p q))
      (ZT.ofNat m*(total E w m y-ZT.ofNat (m*F)*g)) := by
  unfold packet at h
  ipra_rcases h as ⟨mass,norm,tests⟩
  have cmp := averaged A E w m y _ tests
  have lower : Γ ⊢[PRAAx] zle (ZT.ofNat m*(ZT.ofNat F*g))
      (ZT.ofNat F*value p q+total E w m y) :=
    zle_congr (by simp only [ZT.toZ_mul,ZT.toZ_ofNat,natEq mass])
      (by rw [ZT.toZ_add,ZT.toZ_add,ZT.toZ_eq norm]) cmp
  ipra_zle 𝔞 m*zsl lower

#print axioms averaged
#print axioms local_bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalEmbeddingMean
