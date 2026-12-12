import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitUpperLayout

/-! Read a support word from off-diagonal entries. For each
digit it suffices to give one address containing that digit.
No search through the list of all words is needed. -/

set_option autoImplicit false
set_option maxHeartbeats 215000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit

open_ipra exports
open SpreadSingular
open LeanProofs.IPRA.Analysis.GaussianRationalPermutationSum
  (contract subst_contract boundedRange inverseLaw subst_boundedRange subst_inverseLaw)
open SpreadKrylov hiding digit
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def atAddress (p N a h : PTm n) := cell p N a (fstT h) (fstT (sndT h)) (sndT (sndT h))

def address (D : PTm 3) (N s z t h : PTm n) :=
  let i := fstT (sndT h)
  let j := sndT (sndT h)
  lt (fstT h) s ⋏ lt i j ⋏ lt j N ⋏ inst3 D i j (pairT (fstT h) z) ≐ t

def addresses (D : PTm 3) (E : PTm 2) (N s m z : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift m) ⟶
    address D (Syn.shift N) (Syn.shift s) (Syn.shift z) (var 0) (inst2 E (var 0) (Syn.shift z)))

def readAddress (E : PTm 2) : PTm 2 :=
  let t := var 1
  atAddress (fstT (fstT t)) (sndT (fstT t)) (fstT (sndT t)) (inst2 E (var 0) (sndT (sndT t)))

def unpack (E : PTm 2) (p N m z a : PTm n) := word (readAddress E) p m (args p N a z)

ipra_subst atAddress
ipra_subst address
ipra_subst addresses [Syn.subst_shift,Syn.shift_subst]
ipra_subst unpack

theorem read_address (E : PTm 2) (p N z a t : PTm n) :
    Γ ⊢[PRAAx] inst2 (readAddress E) t (args p N a z) ≐ atAddress p N a (inst2 E t z) := by
  change Γ ⊢[PRAAx] Syn.subst ![t,args p N a z] (readAddress E) ≐ _
  simp only [readAddress,subst_atAddress,subst_inst2,subst_fstT,subst_sndT,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_pair_simp using [args,subst_atAddress,subst_inst2]

theorem unpack_digit (E : PTm 2) (p N m z a t : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (ht : Γ ⊢[PRAAx] lt t m) :
    Γ ⊢[PRAAx] digit p (unpack E p N m z a) t ≐ atAddress p N a (inst2 E t z) := by
  refine (read_word _ _ _ _ _ hp ht).eqTrans ?_
  refine (congrAp2 remF (read_address _ _ _ _ _ _) (.eqRefl _)).eqTrans ?_
  exact Euler.rem_small hp (Euler.rem_lt hp _)

theorem read_affine (D : PTm 3) (p N s z u t h : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (loc : Γ ⊢[PRAAx] address D N s z t h) :
    Γ ⊢[PRAAx] atAddress p N (affine p N s (layout D p N s u z)) h ≐ digit p u t := by
  dsimp only [address] at loc
  ipra_rcases loc as ⟨hl,e,hj,key⟩
  have hi := lt_of_le_of_lt (le_of_lt e) hj
  have b := (identity_cell _ _ _ _ _ _ hp hl hi hj).eqTrans (eqb_zero_of_lt e)
  have a := layout_cell (Γ := Γ) D p N s u z _ _ _ hp hl hi hj
  ipra_rw [key] at a using [subst_digit]
  refine (add_cell _ _ _ _ _ _ _ _ hp hl hi hj).eqTrans ?_
  exact (congrAp2 remF ((congrAdd b a).eqTrans (zero_add _)) (.eqRefl _)).eqTrans
    (Euler.rem_small hp (Euler.rem_lt hp _))

#print axioms unpack_digit
#print axioms read_affine

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit
