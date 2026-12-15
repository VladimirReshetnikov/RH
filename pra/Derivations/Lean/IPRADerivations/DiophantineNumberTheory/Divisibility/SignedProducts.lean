import IPRADerivations.DiophantineNumberTheory.Divisibility.SignedSum
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Factorization.ValuationAdd
import IPRADerivations.Core.LogicTactics

/-! The signed jet sum. A monomial contributes a natural factorial
product times two integral coefficients. Indices outside the polynomial
support may have arbitrary factorial products or series coefficients. -/

set_option autoImplicit false
set_option maxHeartbeats 630000
set_option maxRecDepth 6400

namespace LeanProofs.IPRA.DiophantineNumberTheory.SignedDivisibility

open_ipra exports
open LeanProofs.IPRA.Foundations.GapDecision (zabs subst_zabs zabs_congr zabs_ofNat)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (val)
open LeanProofs.IPRA.AnalyticNumberTheory.ValuationAdd (le_val_of_dvd dvd_of_le_val)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def jetBody (c : PTm 2) (Q G : ZB) : ZB :=
  let a := ZT.ofNat c*((⟨Q.pos,Q.neg⟩ : ZT 2)*⟨G.pos,G.neg⟩)
  ⟨a.pos,a.neg⟩

def jet (c : PTm 2) (Q G : ZB) (m y : PTm n) := (jetBody c Q G).sum m y
ipra_subst jet [ZT.subst,ZB.sum]

theorem jet_body_at (c : PTm 2) (Q G : ZB) (i y : PTm n) :
    (jetBody c Q G).val i y = ZT.ofNat (inst2 c i y)*(Q.val i y*G.val i y) := by
  change (ZT.ofNat c*((⟨Q.pos,Q.neg⟩ : ZT 2)*⟨G.pos,G.neg⟩)).subst ![i,y] = _
  rw [ZT.subst_mul,ZT.subst_ofNat,ZT.subst_mul]
  rfl

theorem dvd_jet_term (D c : PTm n) (a b : ZT n) (hd : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] ZT.eq a (ZT.ofNat zero) ⋎ dvd D c) :
    Γ ⊢[PRAAx] dvd D (zabs (ZT.ofNat c*(a*b))) := by
  ipra_cases h as [hz,hc] with [hd]
  · have e : (ZT.eq a (ZT.ofNat zero) :: Γ) ⊢[PRAAx] ZT.eq (ZT.ofNat c*(a*b)) (ZT.ofNat zero) := by
      refine ZT.derive ?_
      rw [ZT.toZ_mul,ZT.toZ_mul,ZT.toZ_eq hz]
      ipra_close
    exact dvd_congr ((zabs_congr (ZT.toZ_eq e)).eqTrans (zabs_ofNat zero)).eqSymm
      (dvd_congr_left (Common.pos_of_one_le hd).eqSymm (dvd_zero _))
  · exact dvd_signed_mul _ _ _ hd (dvd_congr (zabs_ofNat c).eqSymm hc)

def factorSupport (c : PTm 2) (Q : ZB) (D m y : PTm n) := Fm.all (lt (var 0) (Syn.shift m) ⟶
  (ZT.eq (Q.val (var 0) (Syn.shift y)) (ZT.ofNat zero) ⋎
    dvd (Syn.shift D) (inst2 c (var 0) (Syn.shift y))))
private theorem subst_cell {l : ℕ} (σ : Fin n → PTm l) (Q : ZB) (i y : PTm n) :
    (Q.val i y).subst σ = Q.val (Syn.subst σ i) (Syn.subst σ y) := by
  simp only [ZT.subst,ZB.val,subst_inst2]

ipra_subst factorSupport [dvd,subst_cell,Syn.subst_shift,Syn.shift_subst]

theorem dvd_jet (c : PTm 2) (Q G : ZB) (D m y : PTm n)
    (hd : Γ ⊢[PRAAx] le one D) (h : Γ ⊢[PRAAx] factorSupport c Q D m y) :
    Γ ⊢[PRAAx] dvd D (zabs (jet c Q G m y)) := by
  refine dvd_signed_sum _ _ _ _ hd ?_
  ipra_enter [hi] with [hd]
  rw [jet_body_at]
  exact dvd_jet_term _ _ _ _ hd (h.allOpen.wk.impE hi)

theorem dvd_jet_power (c : PTm 2) (Q G : ZB) (p k m y : PTm n)
    (hp : Γ ⊢[PRAAx] le two p)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      (ZT.eq (Q.val (var 0) (Syn.shift y)) (ZT.ofNat zero) ⋎
        le (Syn.shift k) (val (Syn.shift p) (inst2 c (var 0) (Syn.shift y)))))) :
    Γ ⊢[PRAAx] dvd (pw p k) (zabs (jet c Q G m y)) := by
  refine dvd_jet _ _ _ _ _ _ (pw_one_le (le_trans Common.one_le_two hp) k) ?_
  unfold factorSupport
  ipra_enter [hi] with [hp]
  have e := h.allOpen.wk.impE hi
  exact .orE e (.orI₁ Prf.hyp0) (.orI₂ (dvd_of_le_val hp.wk Prf.hyp0))

theorem jet_valuation (c : PTm 2) (Q G : ZB) (p k m y : PTm n)
    (hp : Γ ⊢[PRAAx] le two p)
    (h : Γ ⊢[PRAAx] factorSupport c Q (pw p k) m y)
    (hn : Γ ⊢[PRAAx] le one (zabs (jet c Q G m y))) :
    Γ ⊢[PRAAx] le k (val p (zabs (jet c Q G m y))) :=
  le_val_of_dvd hp (Common.pos_of_one_le hn)
    (dvd_jet _ _ _ _ _ _ (pw_one_le (le_trans Common.one_le_two hp) k) h)

#print axioms dvd_jet
#print axioms dvd_jet_power
#print axioms jet_valuation

end LeanProofs.IPRA.DiophantineNumberTheory.SignedDivisibility
