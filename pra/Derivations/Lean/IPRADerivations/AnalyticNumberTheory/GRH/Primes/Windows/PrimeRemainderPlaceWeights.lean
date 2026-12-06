import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderCofinalWeightBase

/-! The original place weights are the exact quotients of the common
long order at the near and far cutoffs. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderPlaceWeights

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

def offWeight (x N b : PTm n) : PTm n := quo (x*b) N

def placeWeight (member x N b : PTm n) : PTm n :=
  eqb member one*b+monus one (eqb member one)*offWeight x N b

def placeCutoff (member x N : PTm n) : PTm n :=
  eqb member one*x+monus one (eqb member one)*N

ipra_subst offWeight [subst_ap2, PTm.subst_mul]
ipra_subst placeWeight [subst_eqb, PTm.subst_mul, PTm.subst_add, PTm.subst_monus, PTm.subst_succ, PTm.subst_zero]
ipra_subst placeCutoff [subst_eqb, PTm.subst_mul, PTm.subst_add, PTm.subst_monus, PTm.subst_succ, PTm.subst_zero]

/-- Both original weight values are positive multiples of the
conductor. The off weight makes the long-order division exact. -/
theorem split_weight_bounds (q x N b : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hx : Γ ⊢[PRAAx] le one x)
    (hN : Γ ⊢[PRAAx] le x N) (hb : Γ ⊢[PRAAx] le one b)
    (div : Γ ⊢[PRAAx] dvd (q*N) b) :
    let w := offWeight x N b
    Γ ⊢[PRAAx] dvd q b ⋏ dvd q w ⋏ le one w ⋏ le w b ⋏ N*w ≐ x*b := by
  intro w
  let d := q*N
  let j := quo b d
  have Npositive := le_trans hx hN
  have dPositive := Common.one_le_mul q N hq Npositive
  have hd := Common.pos_of_one_le dPositive
  have hq' := Common.pos_of_one_le hq
  have hN' := Common.pos_of_one_le Npositive
  have dvdD := (congrAp2 remF (.eqRefl b) hd).eqSymm.eqTrans div
  have bRead : Γ ⊢[PRAAx] b ≐ d*j :=
    (eq_of_dvd dvdD).eqTrans (congrMul hd.eqSymm (congrAp2 quoF (.eqRefl b) hd.eqSymm))
  have partition : Γ ⊢[PRAAx] x*b ≐ N*(q*(x*j)) :=
    (congrMul (.eqRefl x) bRead).eqTrans (by dsimp only [d]; ipra_ring)
  have wRead : Γ ⊢[PRAAx] w ≐ q*(x*j) := Division.quo_eq_mul hN' partition
  have exactProduct : Γ ⊢[PRAAx] N*w ≐ x*b :=
    (congrMul (.eqRefl N) wRead).eqTrans partition.eqSymm
  have dividesB : Γ ⊢[PRAAx] dvd q b := by
    have eq : Γ ⊢[PRAAx] b ≐ succ (pred q)*(N*j) :=
      (bRead.eqTrans (mul_assoc q N j)).eqTrans (congrMul hq' (.eqRefl _))
    exact (congrAp2 remF (.eqRefl b) hq').eqTrans (dvd_of_eq eq)
  have dividesW : Γ ⊢[PRAAx] dvd q w :=
    (congrAp2 remF (.eqRefl w) hq').eqTrans (dvd_of_eq (wRead.eqTrans (congrMul hq' (.eqRefl _))))
  have dBound : Γ ⊢[PRAAx] le d b := le_congr hd.eqSymm (.eqRefl _)
    (dvd_le dvdD (Common.pos_of_one_le hb))
  have NBound : Γ ⊢[PRAAx] le N b := le_trans
    (le_congr (one_mul N) (.eqRefl _) (mul_le_mul_right N hq)) dBound
  have lower : Γ ⊢[PRAAx] le one w := Division.le_quo_of_mul_le hN'
    (le_congr (Common.mul_one_right N).eqSymm (.eqRefl _) (le_trans NBound
      (le_congr (one_mul b) (.eqRefl _) (mul_le_mul_right b hx))))
  have upper : Γ ⊢[PRAAx] le w b := Common.mul_cancel_le Npositive
    (le_congr exactProduct.eqSymm (.eqRefl _) (mul_le_mul_right b hN))
  exact .andI dividesB (.andI dividesW (.andI lower (.andI upper exactProduct)))

private theorem selected_value {member H L : PTm n} (h : Γ ⊢[PRAAx] member ≐ one) :
    Γ ⊢[PRAAx] eqb member one*H+monus one (eqb member one)*L ≐ H :=
  (congrAdd (congrMul (eqb_of_eq h) (.eqRefl H))
    (congrMul (Common.eqb_compl_zero_of_eq h) (.eqRefl L))).eqTrans (by ipra_ring)

private theorem other_value {member H L : PTm n} (h : Γ ⊢[PRAAx] neg (member ≐ one)) :
    Γ ⊢[PRAAx] eqb member one*H+monus one (eqb member one)*L ≐ L :=
  (congrAdd (congrMul (eqb_of_ne h) (.eqRefl H))
    (congrMul (Common.eqb_compl_one_of_ne h) (.eqRefl L))).eqTrans (by ipra_ring)

/-- Read the bounded place selection at an arbitrary object input. -/
theorem place_weight_bounds (member q x N b : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hx : Γ ⊢[PRAAx] le one x)
    (hN : Γ ⊢[PRAAx] le x N) (hb : Γ ⊢[PRAAx] le one b)
    (div : Γ ⊢[PRAAx] dvd (q*N) b) :
    let w := placeWeight member x N b
    let C := placeCutoff member x N
    Γ ⊢[PRAAx] dvd q w ⋏ le one w ⋏ le w b ⋏ C*w ≐ x*b := by
  intro w C
  have both := split_weight_bounds q x N b hq hx hN hb div
  refine .orE (eq_or_ne member one) ?_ ?_
  · have readW : ((member ≐ one)::Γ) ⊢[PRAAx] w ≐ b := selected_value Prf.hyp0
    have readC : ((member ≐ one)::Γ) ⊢[PRAAx] C ≐ x := selected_value Prf.hyp0
    exact .andI (dvd_congr readW.eqSymm both.andE₁.wk)
      (.andI (le_congr (.eqRefl _) readW.eqSymm hb.wk)
        (.andI (le_congr readW.eqSymm (.eqRefl _) (le_refl b)) (congrMul readC readW)))
  · have readW : (neg (member ≐ one)::Γ) ⊢[PRAAx] w ≐ offWeight x N b := other_value Prf.hyp0
    have readC : (neg (member ≐ one)::Γ) ⊢[PRAAx] C ≐ N := other_value Prf.hyp0
    exact .andI (dvd_congr readW.eqSymm both.andE₂.andE₁.wk)
      (.andI (le_congr (.eqRefl _) readW.eqSymm both.andE₂.andE₂.andE₁.wk)
        (.andI (le_congr readW.eqSymm (.eqRefl _) both.andE₂.andE₂.andE₂.andE₁.wk)
          ((congrMul readC readW).eqTrans both.andE₂.andE₂.andE₂.andE₂.wk)))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderPlaceWeights
