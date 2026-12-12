import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.FiniteField.AnnihilatorLeast
import IPRADerivations.AnalyticNumberTheory.GRH.Certificates.Reports.ScanTransfer

/-! If a product kills the selected residue, its inner factor
either kills that residue or gives another nonzero residue of
the same ideal killed by the outer factor. Two nonzero factors
of smaller degree are therefore impossible. -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField.Annihilator

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open LeanProofs.ConciseIPRA.PTm (app)

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable {p m H A e W b x y : PTm n}

theorem move (h : Γ ⊢[PRAAx] ring p m H) (ha : Γ ⊢[PRAAx] lt A (pw p m))
    (hb : Γ ⊢[PRAAx] lt b (pw p m)) (hy : Γ ⊢[PRAAx] lt y (pw p m)) :
    Γ ⊢[PRAAx] mul p m H y (mul p m H A b) ≐ mul p m H A (mul p m H y b) := by
  refine (act_assoc h hy ha hb).eqSymm.eqTrans (Prf.eqTrans ?_ (act_assoc h ha hy hb))
  ipra_rw [act_comm h y A] using [subst_mul]

theorem no_split (h : Γ ⊢[PRAAx] least p m H A e W b)
    (ha : Γ ⊢[PRAAx] lt A (pw p m))
    (hx : Γ ⊢[PRAAx] member p e x) (hy : Γ ⊢[PRAAx] member p e y)
    (eq : Γ ⊢[PRAAx] pmul p (width m) x y ≐ fullWord p e W) :
    Γ ⊢[PRAAx] Fm.bot := by
  have r := h.andE₁
  have grow := pw_le_pw_exp (positive r) h.andE₂.andE₂.andE₁
  have xB := lt_of_lt_of_le hx.andE₁ grow
  have yB := lt_of_lt_of_le hy.andE₁ grow
  have t := h.andE₂.andE₂.andE₂.andE₂.andE₂
  have hb := t.andE₁
  have hit := (act_product r xB (lt_of_lt_of_le yB (pw_le_pw_exp (positive r) (le_succ_self m)))
    (act_lt r A b)).eqSymm
  ipra_rw [eq,move r ha hb yB] at hit using [subst_mul]
  have kill := hit.eqTrans t.andE₂.andE₂
  have v := move r ha hb yB
  ipra_cases (eq_or_ne (mul p m H A (mul p m H y b)) zero) as [z,nz]
    with [h,hx,hy,t,kill,v]
  · exact hy.andE₂.impE (short_zero h hy.andE₁ t.andE₁ t.andE₂.andE₁ (v.eqTrans z))
  · exact hx.andE₂.impE (short_zero h hx.andE₁ (act_lt h.andE₁ _ _) nz kill)

theorem divisor_test (h : Γ ⊢[PRAAx] least p m H A e W b) (ha : Γ ⊢[PRAAx] lt A (pw p m))
    {j U : PTm n} (hj : Γ ⊢[PRAAx] le one j) (he : Γ ⊢[PRAAx] lt j e)
    (hu : Γ ⊢[PRAAx] lt U (pw p j)) :
    Γ ⊢[PRAAx] app PacketPolynomial.divides (five p j U e W) ≐ zero := by
  have small : Γ ⊢[PRAAx] lt (monus e j) e := by
    have s := Common.pos_of_one_le hj
    ipra_rw [s]
    exact Common.monus_succ_lt _ _ (le_of_lt (lt_congr s (.eqRefl _) he))
  ipra_cases (bit_cases (divides_le_one p j U e W)) as [z,yes] with [h,ha,he,hu,small]
  · exact z
  have hp := h.andE₁.andE₁
  have base := positive h.andE₁
  have hm := lt_of_le_of_lt h.andE₂.andE₂.andE₁ (room m)
  have dec := word_of_divides_at_width hp hu h.andE₂.andE₂.andE₂.andE₁ hm yes
  exact .botE _ (no_split h ha (.andI (full_lt_width hp hu he) (monic_ne base _ _))
    (.andI (full_lt_width hp dec.andE₂.andE₁ small) (monic_ne base _ _)) dec.andE₂.andE₂)

#print axioms no_split
#print axioms divisor_test

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField.Annihilator
