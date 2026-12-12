import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadPairingFlat
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadComplexChannels
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadRealTrace

/-! A Gaussian trace pairing is the ordinary dot product of two
real integer columns, after squaring the common denominator. -/

set_option autoImplicit false
set_option maxHeartbeats 380000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPairingFlat

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (represents subst_represents qmul_represents)
open GaussianRationalConjugation (point_represents)
open GaussianRationalReciprocal (re_conjugate im_conjugate)
open GaussianRootAlgebra (re_mul)
open ComplexLogarithmRemainder (code subst_code eval_re_code eval_im_code)
open FiniteGramEnergy (entry)
open SpreadProjectionPairing (pairing)
open SpreadRealTrace (reads change_read accumulate)
open SpreadPositiveGram (dot products products_at channels interleave subst_entry)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def clears (U V : ZB3) (A L g x R : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift L*Syn.shift L) ⟶
    represents (slot (Syn.shift A) (Syn.shift L) (var 0))
      (code (entry U (var 0) (Syn.shift g) (Syn.shift x))
        (entry V (var 0) (Syn.shift g) (Syn.shift x))) (Syn.shift R))

ipra_subst clears [Syn.subst_shift,Syn.shift_subst,subst_entry]

theorem slot_at (U V : ZB3) (A L g x R t : PTm n)
    (a : Γ ⊢[PRAAx] clears U V A L g x R) (ht : Γ ⊢[PRAAx] lt t (L*L)) :
    Γ ⊢[PRAAx] represents (slot A L t) (code (entry U t g x) (entry V t g x)) R := by
  ipra_elim a at t with [ht] using [clears,subst_entry,subst_represents,subst_code,subst_slot]

theorem product_read (U V : ZB3) (A B L g h x R t : PTm n)
    (hR : Γ ⊢[PRAAx] le one R)
    (a : Γ ⊢[PRAAx] clears U V A L g x R) (b : Γ ⊢[PRAAx] clears U V B L h x R)
    (ht : Γ ⊢[PRAAx] lt t (L*L)) :
    Γ ⊢[PRAAx] reads (inst2 body t (data A B L))
      ((products U U+products V V).val t (SpreadPositiveGram.data g h x x)) (R*R) := by
  have r := qmul_represents _ _ _ _ _ _ hR hR
    (point_represents _ _ _ hR (slot_at U V A L g x R t a ht)) (slot_at U V B L h x R t b ht)
  refine change_read (body_at A B L t).eqSymm ?_ r.andE₁
  rw [re_mul,re_conjugate,im_conjugate,eval_re_code,eval_re_code,eval_im_code,eval_im_code,
    SpreadGramExchange.val_add,products_at,products_at]
  ring

theorem real_product (U V : ZB3) (A B L g h x R : PTm n)
    (hL : Γ ⊢[PRAAx] le one L) (hR : Γ ⊢[PRAAx] le one R)
    (a : Γ ⊢[PRAAx] clears U V A L g x R) (b : Γ ⊢[PRAAx] clears U V B L h x R) :
    Γ ⊢[PRAAx] reads (pairing A B L L)
      (dot (interleave U V) (interleave U V) (L*L+L*L) g h x x) (R*R) := by
  refine change_read (expand A B L hL) ?_
    (accumulate body (products U U+products V V) (L*L) (data A B L) (SpreadPositiveGram.data g h x x) _
      (Common.one_le_mul _ _ hR hR) ?_)
  · rw [ZB.toZ_sum_add,ZT.toZ_eq (channels U V _ _ _ _ _),ZT.toZ_add]
    rfl
  · ipra_enter [ht] with [hR,a,b] using [subst_data,SpreadPositiveGram.subst_data,subst_clears]
    exact product_read U V _ _ _ _ _ _ _ _ hR a b ht

#print axioms real_product

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPairingFlat
