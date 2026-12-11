import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaDetectorGrid

/-! Read each clipped shell as a consecutive segment of the detector's
zero-based panel indices. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaDetectorShellPanels

open_ipra
open TwistThetaDetectorGrid (clippedStart clipped_zero clipped_final clipped_mono
  gridEnd panelCount endpoint shellCount original_shell_of_clipped)
open TwistThetaDyadicQuadrature (shellStart)
open LeanProofs.IPRA.DiophantineNumberTheory.FractionCount (monus_mono)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def offset (K T k g : PTm n) : PTm n := monus (clippedStart K T k g) K

def shellPanels (K T k g : PTm n) : PTm n := monus (offset K T k (succ g)) (offset K T k g)

ipra_subst offset
ipra_subst shellPanels

theorem offset_zero (K T k : PTm n) (hT : Γ ⊢[PRAAx] le one T) :
    Γ ⊢[PRAAx] offset K T k zero ≐ zero :=
  monus_eq_zero_of_eq (clipped_zero K T k hT).eqSymm

theorem offset_final (K k W : PTm n) (hk : Γ ⊢[PRAAx] le one k)
    (hT : Γ ⊢[PRAAx] le one (pw W k)) :
    Γ ⊢[PRAAx] offset K (pw W k) k (shellCount W) ≐ panelCount K (pw W k) :=
  Common.monus_of_eq ((clipped_final K k W hk).eqTrans (endpoint K (pw W k) hT).eqSymm)

theorem offset_step (K T k g : PTm n) :
    Γ ⊢[PRAAx] offset K T k (succ g) ≐ offset K T k g+shellPanels K T k g :=
  eq_add_of_le (monus_mono (clipped_mono K T k g))

private theorem numerator_at_offset (K T k g : PTm n) (hT : Γ ⊢[PRAAx] le one T) :
    Γ ⊢[PRAAx] K+offset K T k g ≐ clippedStart K T k g := by
  let s := shellStart K k g
  let E := gridEnd K T
  have left : Γ ⊢[PRAAx] le K s :=
    le_congr (Common.mul_one_right K) (.eqRefl _) (mul_le_mul_left K (pw_one_le Common.one_le_two _))
  have right : Γ ⊢[PRAAx] le K E := by
    have h : Γ ⊢[PRAAx] le one (num 16*T) := by ipra_pos with [hT]
    exact le_congr (one_mul K) (.eqRefl _) (mul_le_mul_right K h)
  ipra_cases (le_total s E) as [inside, outside] with [left,right]
  · have read : _ ⊢[PRAAx] clippedStart K T k g ≐ s := Common.monus_monus_of_le inside
    exact (congrAdd (.eqRefl K) (congrMonus read (.eqRefl K))).eqTrans
      ((eq_add_of_le left).eqSymm.eqTrans read.eqSymm)
  · have read : _ ⊢[PRAAx] clippedStart K T k g ≐ E := monus_eq_of_right_zero outside
    exact (congrAdd (.eqRefl K) (congrMonus read (.eqRefl K))).eqTrans
      ((eq_add_of_le right).eqSymm.eqTrans read.eqSymm)

/-- The local shell address is a genuine detector panel at the same
unscaled numerator used by the analytic time bound. -/
theorem panel_address (K T k g i : PTm n) (hT : Γ ⊢[PRAAx] le one T)
    (hi : Γ ⊢[PRAAx] lt i (shellPanels K T k g)) :
    let j := offset K T k g+i
    Γ ⊢[PRAAx] lt j (panelCount K T) ⋏ le (shellStart K k g) (K+j) := by
  intro j
  let I := offset K T k g
  let A := clippedStart K T k g
  let B := clippedStart K T k (succ g)
  let E := gridEnd K T
  have advance : Γ ⊢[PRAAx] lt j (offset K T k (succ g)) :=
    lt_congr (.eqRefl _) (offset_step K T k g).eqSymm
      (le_congr (add_succ I i) (.eqRefl _) (add_le_add_left I hi))
  have endRead := numerator_at_offset K T k (succ g) hT
  have inside : Γ ⊢[PRAAx] lt (K+j) B :=
    lt_congr (.eqRefl _) endRead
      (le_congr (add_succ K j) (.eqRefl _) (add_le_add_left K advance))
  have before : Γ ⊢[PRAAx] le (offset K T k (succ g)) (panelCount K T) :=
    le_congr (.eqRefl _) (Common.monus_of_eq (endpoint K T hT).eqSymm)
      (monus_mono (Common.monus_le_self E (monus E (shellStart K k (succ g)))))
  have atStart := (add_assoc K I i).eqSymm.eqTrans (congrAdd (numerator_at_offset K T k g hT) (.eqRefl i))
  have lower : Γ ⊢[PRAAx] le A (K+j) := le_congr (.eqRefl _) atStart.eqSymm (le_add_right A i)
  exact .andI (lt_of_lt_of_le advance before) (original_shell_of_clipped K T k g j lower inside)

#print axioms panel_address

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaDetectorShellPanels
