import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaParityDirections

/-! A primitive recursive double sum of the original Gaussian samples over the inverse parity image of a signed rectangle. -/

set_option autoImplicit false
set_option maxHeartbeats 315000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaParityCut

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalHorner (qmul qadd qzero)
open MetricTactics (distance_refl distance_zero_of_bounded)
open TerminalVacuumJacobiIndex (mode subst_mode paired subst_paired)
open TerminalVacuumJacobiSigmaParityMask (mask subst_mask excess remove_term keep fits_of_zero)
open TerminalVacuumJacobiSigmaParityRadius (radius subst_radius width subst_width core inBox)
open TerminalVacuumJacobiSigmaParityRadial (cell product_decay pairCap subst_pairCap)
open TerminalVacuumJacobiSigmaParityBoundary (clippedCell subst_clippedCell)
open GaussianRationalFiniteSum (sum subst_sum sum_index_congr)
open TerminalVacuumJacobiSigmaParityDirections (screened subst_screened errorCap subst_errorCap)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def args (p q N c e L : PTm n) (a b r s : ZT n) :=
  pairT (pairT (pairT p q) (pairT (pairT N c) (pairT e L)))
    (pairT (pairT (pairT a.pos a.neg) (pairT b.pos b.neg))
      (pairT (pairT r.pos r.neg) (pairT s.pos s.neg)))
ipra_subst args

private def summand (p q N c e L ap an bp bn rp rn sp sn j k : PTm n) :=
  screened p q N c e L j k ⟨ap,an⟩ ⟨bp,bn⟩ ⟨rp,rn⟩ ⟨sp,sn⟩

private theorem subst_summand {m : ℕ} (σ : Fin n → PTm m)
    (p q N c e L ap an bp bn rp rn sp sn j k : PTm n) :
    Syn.subst σ (summand p q N c e L ap an bp bn rp rn sp sn j k) =
      summand (Syn.subst σ p) (Syn.subst σ q) (Syn.subst σ N) (Syn.subst σ c)
        (Syn.subst σ e) (Syn.subst σ L) (Syn.subst σ ap) (Syn.subst σ an)
        (Syn.subst σ bp) (Syn.subst σ bn) (Syn.subst σ rp) (Syn.subst σ rn)
        (Syn.subst σ sp) (Syn.subst σ sn) (Syn.subst σ j) (Syn.subst σ k) := by
  simp only [summand,subst_screened]
  rfl

def innerBody : PTm 2 :=
  let x := sndT (var 1)
  let pq := fstT (fstT x)
  let nc := fstT (sndT (fstT x))
  let el := sndT (sndT (fstT x))
  let a := fstT (fstT (sndT x))
  let b := sndT (fstT (sndT x))
  let r := fstT (sndT (sndT x))
  let s := sndT (sndT (sndT x))
  summand (fstT pq) (sndT pq) (fstT nc) (sndT nc) (fstT el) (sndT el)
    (fstT a) (sndT a) (fstT b) (sndT b) (fstT r) (sndT r) (fstT s) (sndT s)
    (fstT (var 1)) (var 0)

theorem inner_at (p q N c e L j k : PTm n) (a b r s : ZT n) :
    Γ ⊢[PRAAx] inst2 innerBody k (pairT j (args p q N c e L a b r s)) ≐
      screened p q N c e L j k a b r s := by
  change Γ ⊢[PRAAx] inst2 innerBody k (pairT j (args p q N c e L a b r s)) ≐
    summand p q N c e L a.pos a.neg b.pos b.neg r.pos r.neg s.pos s.neg j k
  simp only [inst2,innerBody,subst_summand,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_congr (summand (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7)
    (var 8) (var 9) (var 10) (var 11) (var 12) (var 13) (var 14) (var 15) : PTm 16)
    with [(by ipra_pair_simp using [args]),
      (by ipra_pair_simp using [args]),
      (by ipra_pair_simp using [args]),
      (by ipra_pair_simp using [args]),
      (by ipra_pair_simp using [args]),
      (by ipra_pair_simp using [args]),
      (by ipra_pair_simp using [args]),
      (by ipra_pair_simp using [args]),
      (by ipra_pair_simp using [args]),
      (by ipra_pair_simp using [args]),
      (by ipra_pair_simp using [args]),
      (by ipra_pair_simp using [args]),
      (by ipra_pair_simp using [args]),
      (by ipra_pair_simp using [args]),
      fst_pair _ _, .eqRefl k] using [subst_summand]

def outerBody : PTm 2 := sum innerBody (fstT (var 1)) (pairT (var 0) (sndT (var 1)))
def skew (p q N c e L H : PTm n) (a b r s : ZT n) :=
  sum outerBody H (pairT H (args p q N c e L a b r s))
ipra_subst skew

theorem outer_at (H j x : PTm n) :
    Γ ⊢[PRAAx] inst2 outerBody j (pairT H x) ≐ sum innerBody H (pairT j x) := by
  simp only [outerBody,inst2,subst_sum,subst_fstT,subst_pairT,subst_sndT,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  exact sum_index_congr _ (fst_pair _ _) (congrPairT (.eqRefl j) (snd_pair _ _))

#print axioms inner_at
#print axioms outer_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaParityCut
