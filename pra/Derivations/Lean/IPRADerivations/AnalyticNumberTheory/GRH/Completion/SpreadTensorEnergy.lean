import IPRADerivations.Core.BlockSum
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadPositiveGram

/-! Nonnegative pairing of two integer Gram matrices. The witness
is an ordinary sum of squared signed coordinates. -/

set_option autoImplicit false
set_option maxHeartbeats 340000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPositiveGram

open_ipra
open FiniteGramEnergy (entry energy energy_eq_gram)
open LeanProofs.IPRA.BlockSum (flatten flatB flat_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem tensor_dot (A B : ZB3) (L K g h x y : PTm n) (hL : Γ ⊢[PRAAx] L ≐ succ (pred L)) :
    let C := tensor A B
    let z := pairT L (pairT x y)
    ZT.toZ Γ (dot C C (K*L) g h z z) =
      ZT.toZ Γ (dot A A L g h x x)*ZT.toZ Γ (dot B B K g h y y) := by
  intro C z
  refine (ZB.toZ_sum_congr _ _ _ _ _
    ?_).trans (SignedGridProduct.sum_eq (products A A) (products B B) L K (data g h x x) (data g h y y) hL)
  ipra_enter [hi] using [C,z,subst_data]
  apply ZT.derive
  rw [products_at,tensor_at,tensor_at]
  have p := SignedGridProduct.body_at (Γ := lt (var 0) (Syn.shift K*Syn.shift L) :: Γ.map Fm.shift)
    (products A A) (products B B) (var 0) (Syn.shift L)
    (data (Syn.shift g) (Syn.shift h) (Syn.shift x) (Syn.shift x))
    (data (Syn.shift g) (Syn.shift h) (Syn.shift y) (Syn.shift y))
  have e := congrArg₂ (· - ·) (natEq p.andE₁) (natEq p.andE₂)
  refine Eq.trans ?_ e.symm
  change _ = ZT.toZ _ ((products A A).val _ _ * (products B B).val _ _)
  rw [ZT.toZ_mul,products_at,products_at]
  simp only [Syn.shift]
  ring

def matchesAt (A B F : ZB3) (G L K x y z g : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift G) ⟶ ZT.eq (entry F (Syn.shift g) (var 0) (Syn.shift z))
    (dot A A (Syn.shift L) (Syn.shift g) (var 0) (Syn.shift x) (Syn.shift x) *
      dot B B (Syn.shift K) (Syn.shift g) (var 0) (Syn.shift y) (Syn.shift y)))

def pairing (A B F : ZB3) (G L K x y z : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift G) ⟶
    matchesAt A B F (Syn.shift G) (Syn.shift L) (Syn.shift K) (Syn.shift x) (Syn.shift y)
      (Syn.shift z) (var 0))

ipra_subst matchesAt [Syn.subst_shift,Syn.shift_subst,ZT.subst_eq,subst_entry,subst_dot]
ipra_subst pairing [Syn.subst_shift,Syn.shift_subst]

theorem at_pair (A B F : ZB3) (G L K x y z g h : PTm n)
    (e : Γ ⊢[PRAAx] pairing A B F G L K x y z) (hg : Γ ⊢[PRAAx] lt g G) (hh : Γ ⊢[PRAAx] lt h G) :
    Γ ⊢[PRAAx] ZT.eq (entry F g h z) (dot A A L g h x x * dot B B K g h y y) := by
  have t : Γ ⊢[PRAAx] matchesAt A B F G L K x y z g := by
    ipra_elim e at g with [hg] using [pairing,subst_matchesAt]
  ipra_elim t at h with [hh] using [matchesAt,ZT.subst_eq,subst_entry,subst_dot]

def witness (A B : ZB3) (G L K x y : PTm n) :=
  energy (tensor A B) G (K*L) (pairT L (pairT x y))

theorem nonnegative (A B F : ZB3) (G L K x y z : PTm n)
    (hG : Γ ⊢[PRAAx] le one G) (hL : Γ ⊢[PRAAx] le one L)
    (e : Γ ⊢[PRAAx] pairing A B F G L K x y z) :
    Groth.ι (Q.mk Γ (witness A B G L K x y)) = ZT.toZ Γ (F.rows.sum G (pairT G z)) := by
  let P : ZB := ⟨flatB F.pos,flatB F.neg⟩
  have g := Common.pos_of_one_le hG
  have v : ZT.toZ Γ (P.sum (G*G) (pairT G z)) = ZT.toZ Γ (F.rows.sum G (pairT G z)) :=
    congrArg₂ (· - ·) (natEq (flatten F.pos g)) (natEq (flatten F.neg g))
  refine (energy_eq_gram _ _ _ _ g).trans ((ZB.toZ_sum_congr _ P _ _ _ ?_).trans v)
  ipra_enter [hi] with [hG,hL,e] using [subst_pairing]
  apply ZT.derive
  rw [gram_dot,tensor_dot _ _ _ _ _ _ _ _ (Common.pos_of_one_le hL)]
  have pos := Common.pos_of_one_le hG
  have t := at_pair A B F _ _ _ _ _ _ _ _ e (Division.quo_lt_of_lt_mul pos hi)
    (div_mod_at (x := var 0) pos).andE₂
  have u := ZT.toZ_eq t
  rw [ZT.toZ_mul] at u
  refine u.symm.trans ?_
  exact congrArg₂ (· - ·) (natEq (flat_at F.pos _ _ _)).symm (natEq (flat_at F.neg _ _ _)).symm

#print axioms nonnegative

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPositiveGram
