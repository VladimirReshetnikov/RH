import IPRADerivations.Algebra.FiniteFields.Orbits.OrbitMinimalRelation
import IPRADerivations.Algebra.FiniteFields.Orbits.OrbitWordProduct

/-! # Irreducibility of the least relation

A proper monic divisor and its cofactor are both too short to
vanish. Their product would then have a nonzero value in the field,
contradicting the defining root condition. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField.Minimal

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open LeanProofs.ConciseIPRA.PTm (app)
open HeckeColengthIrreducibleSearch (monicIrreducibleBit)
open HeckeColengthIrreducibleCertificate (monic_irreducible_word_of_no_proper_divisor)
open OrbitRead (eval_mul eval_lt evaluateWord subst_evaluateWord scaled)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p d H x e w j u : PTm n}

theorem proper_value (h : Γ ⊢[PRAAx] relation p d H x e w)
    (hj : Γ ⊢[PRAAx] lt j e) (hu : Γ ⊢[PRAAx] lt u (pw p j)) :
    Γ ⊢[PRAAx] member p d (evaluateWord p d H x (fullWord p j u)) := by
  have sm := full_lt_width (base h.andE₁) hu hj
  have nz := Annihilator.monic_ne (pos h.andE₁) j u
  exact .andI (eval_lt h.andE₁ _ _) (.impI (nz.wk.impE (no_short h.wk sm.wk .hyp0)))

theorem divisor_test (h : Γ ⊢[PRAAx] relation p d H x e w)
    (hj : Γ ⊢[PRAAx] le one j) (he : Γ ⊢[PRAAx] lt j e)
    (hu : Γ ⊢[PRAAx] lt u (pw p j)) :
    Γ ⊢[PRAAx] app PacketPolynomial.divides (five p j u e w) ≐ zero := by
  ipra_cases (bit_cases (divides_le_one p j u e w)) as [z,yes] with [h,hj,he,hu]
  · exact z
  let Δ := (app PacketPolynomial.divides (five p j u e w) ≐ one) :: Γ
  have small : Δ ⊢[PRAAx] lt (monus e j) e := by
    have s := Common.pos_of_one_le hj
    ipra_rw [s]
    exact Common.monus_succ_lt _ _ (le_of_lt (lt_congr s (.eqRefl _) he))
  have hp := base h.andE₁
  have ed := h.andE₂.andE₂.andE₂.andE₁
  have hw := h.andE₂.andE₂.andE₂.andE₂.andE₁
  have dec := word_of_divides_at_width hp hu hw (lt_of_le_of_lt ed (OrbitRead.limit d)) yes
  have hv := dec.andE₂.andE₁
  have fit : Δ ⊢[PRAAx] le (succ j + succ (monus e j)) (succ (succ d)) := by
    have t := eq_add_of_le dec.andE₁
    ipra_le! with [t,ed]
  have prod := eval_mul h.andE₁ h.andE₂.andE₁ (Common.one_le_succ _) (full_lt hp hv)
    (full_lt hp hu) (le_trans he ed) fit
  have units := closed h.andE₁ (proper_value h he hu) (proper_value h small hv)
  have step : Δ ⊢[PRAAx] scaled p d (fullWord p j u)
      (fullWord p (monus e j) (quotWord (five p j u e w))) ≐ fullWord p e w := dec.andE₂.andE₂
  ipra_rw [step] at prod using [subst_evaluateWord]
  exact .botE _ (units.andE₂.impE (prod.eqSymm.eqTrans h.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂))

private def row (p e w j : PTm n) :=
  Fm.all (lt (var 0) (pw (Syn.shift p) (Syn.shift j + one)) ⟶
    app PacketPolynomial.divides (five (Syn.shift p) (Syn.shift j + one) (var 0)
      (Syn.shift e) (Syn.shift w)) ≐ zero)

private theorem checks (h : Γ ⊢[PRAAx] relation p d H x e w)
    (hj : Γ ⊢[PRAAx] lt j (monus e one)) :
    Γ ⊢[PRAAx] row p e w j := by
  have u : Γ ⊢[PRAAx] le one (j + one) := le_add_left one j
  have ev := eq_add_of_le h.andE₂.andE₂.andE₁
  have v : Γ ⊢[PRAAx] lt (j + one) e := by ipra_le! with [hj,ev]
  unfold row
  ipra_enter [hu] with [h,u,v] using [subst_relation,subst_app5]
  exact divisor_test h u v hu

theorem field (h : Γ ⊢[PRAAx] relation p d H x e w) :
    Γ ⊢[PRAAx] valid p e w := by
  have tests : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (monus e one)) ⟶
      row (Syn.shift p) (Syn.shift e) (Syn.shift w) (var 0)) := by
    ipra_enter [hj] with [h] using [subst_relation]
    exact checks h hj
  have pos := h.andE₂.andE₂.andE₁
  refine .andI h.andE₁.andE₁ (.andI pos (.andI h.andE₂.andE₂.andE₂.andE₂.andE₁ ?_))
  refine monic_irreducible_word_of_no_proper_divisor p e w pos ?_
  exact (tests.allOpen.wk.impE .hyp0).allOpen.wk.impE .hyp0

#print axioms field

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField.Minimal
