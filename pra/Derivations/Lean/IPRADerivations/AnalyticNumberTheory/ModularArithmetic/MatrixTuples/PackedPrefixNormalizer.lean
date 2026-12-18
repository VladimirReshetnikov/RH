import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedRadicalUpdate

/-! # Normalizing the radical by fixing its image pointwise -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)} {p N b t k A H X R : PTm n}

theorem kills_head (hp : Γ ⊢[PRAAx] le two p) (h : Γ ⊢[PRAAx] N ≐ b+t)
    (hr : Γ ⊢[PRAAx] lt R (size p k N)) (e : Γ ⊢[PRAAx] mul p k N b R (headIn p b t) ≐ zero) :
    Γ ⊢[PRAAx] R ≐ mul p k t N (mul p k N t R (tailIn p b t)) (tailOut p b t) := by
  have u := le_trans Common.one_le_two hp
  refine horizontal_ext hp h hr (mul_lt _ _ _ _ _ u) (e.eqTrans (Prf.eqSymm ?_)) (Prf.eqSymm ?_)
  · exact (mul_assoc _ _ _ _ _ _ _ u).eqTrans
      ((mul_eq _ _ _ _ (.eqRefl _) (tailOut_headIn hp h)).eqTrans (mul_zero _ _ _ _ u))
  exact (mul_assoc _ _ _ _ _ _ _ u).eqTrans
    ((mul_eq _ _ _ _ (.eqRefl _) (tailOut_tailIn hp h)).eqTrans (mul_unit hp (mul_lt _ _ _ _ _ u)))

def onQuotient (p N b t A : PTm n) :=
  mul p t N t (mul p t N N (tailOut p b t) A) (tailIn p b t)

ipra_subst onQuotient [subst_mul,subst_tailOut,subst_tailIn]

theorem quotient_commutes (hp : Γ ⊢[PRAAx] le two p) (h : Γ ⊢[PRAAx] N ≐ b+t)
    (f : Γ ⊢[PRAAx] mul p N N b A (headIn p b t) ≐ headIn p b t) :
    Γ ⊢[PRAAx] mul p t N N (tailOut p b t) A ≐ mul p t t N (onQuotient p N b t A) (tailOut p b t) := by
  have u := le_trans Common.one_le_two hp
  exact kills_head hp h (mul_lt _ _ _ _ _ u) ((mul_assoc _ _ _ _ _ _ _ u).eqTrans
    ((mul_eq _ _ _ _ (.eqRefl _) f).eqTrans (tailOut_headIn hp h)))

theorem quotient_inverse (hp : Γ ⊢[PRAAx] le two p) (h : Γ ⊢[PRAAx] N ≐ b+t)
    (f : Γ ⊢[PRAAx] mul p N N b A (headIn p b t) ≐ headIn p b t)
    (e : Γ ⊢[PRAAx] mul p N N N A H ≐ unit p N) :
    Γ ⊢[PRAAx] mul p t t t (onQuotient p N b t A) (onQuotient p N b t H) ≐ unit p t := by
  have u := le_trans Common.one_le_two hp
  have q := horizontal_lt h (zero_lt _ _ u) (unit_lt _ u)
  refine (mul_assoc _ _ _ _ _ _ _ u).eqSymm.eqTrans
    ((mul_eq _ _ _ _ ?_ (.eqRefl _)).eqTrans (tailOut_tailIn hp h))
  exact (mul_assoc _ _ _ _ _ _ _ u).eqSymm.eqTrans
    ((mul_eq _ _ _ _ (quotient_commutes hp h f).eqSymm (.eqRefl _)).eqTrans (mul_restore hp e q))

theorem normalize_prefix (hp : Γ ⊢[PRAAx] le two p) (h : Γ ⊢[PRAAx] N ≐ b+t)
    (ha : Γ ⊢[PRAAx] lt A (size p N N)) (hx : Γ ⊢[PRAAx] lt X (size p b t))
    (f : Γ ⊢[PRAAx] mul p N N b A (headIn p b t) ≐ headIn p b t) :
    Γ ⊢[PRAAx] mul p N N N (blockShear p N b t X) A ≐
      mul p N N N A (blockShear p N b t (mul p b t t X (onQuotient p N b t A))) := by
  have u := le_trans Common.one_le_two hp
  refine (blockShear_mul hp h hx ha).eqTrans (Prf.eqTrans ?_
    (mul_blockShear hp h ha (mul_lt _ _ _ _ _ u)).eqSymm)
  refine add_eq _ _ _ (.eqRefl _) ((mul_eq _ _ _ _ (.eqRefl _) (quotient_commutes hp h f)).eqTrans ?_)
  exact (mul_assoc _ _ _ _ _ _ _ u).eqSymm.eqTrans (mul_eq _ _ _ _
    ((mul_assoc _ _ _ _ _ _ _ u).eqTrans (mul_eq _ _ _ _ f.eqSymm (.eqRefl _))) (.eqRefl _))

#print axioms kills_head
#print axioms quotient_inverse
#print axioms normalize_prefix

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
