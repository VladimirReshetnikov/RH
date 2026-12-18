import IPRADerivations.Algebra.PolynomialWords.PolyAddLaws
import IPRADerivations.Combinatorics.PermutationAverage
import IPRADerivations.Core.EvalTactics
import IPRADerivations.Core.RewriteTactics

/-! # Additive translations on finite coefficient words

Any family of increments acts by permutations, with inverse given
by negating the increment. Neither the increment nor the index set
needs a bound in terms of the radix. -/

set_option autoImplicit false
set_option maxHeartbeats 95000

namespace LeanProofs.IPRA.Algebra.WordTranslations

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Combinatorics.FiniteRetraction (embeds)
open LeanProofs.IPRA.Combinatorics.PermutationAverage (moves)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p N X : PTm n}

def plus (p N a b : PTm n) := padd p N a b
def minus (p N a : PTm n) := pneg p N a

theorem subst_plus {m : ℕ} (σ : Fin n → PTm m) (p N a b : PTm n) :
    Syn.subst σ (plus p N a b) = plus (Syn.subst σ p) (Syn.subst σ N)
      (Syn.subst σ a) (Syn.subst σ b) := subst_four σ _ p N a b

theorem subst_minus {m : ℕ} (σ : Fin n → PTm m) (p N a : PTm n) :
    Syn.subst σ (minus p N a) = minus (Syn.subst σ p) (Syn.subst σ N) (Syn.subst σ a) := by
  simp only [minus,pneg,psmul,subst_four,PTm.subst_monus,PTm.subst_succ,PTm.subst_zero]

theorem add_congr (p N : PTm n) {a b c d : PTm n} (h : Γ ⊢[PRAAx] a ≐ c)
    (k : Γ ⊢[PRAAx] b ≐ d) : Γ ⊢[PRAAx] plus p N a b ≐ plus p N c d := by
  ipra_rw [h,k] using [subst_plus]

theorem cancel (v : PTm n) (hp : Γ ⊢[PRAAx] le one p) (hX : Γ ⊢[PRAAx] lt X (pw p N)) :
    Γ ⊢[PRAAx] plus p N (plus p N X v) (minus p N v) ≐ X :=
  (padd_assoc p N hp X v (pneg p N v)).eqTrans ((add_congr p N (.eqRefl X) (padd_neg p N hp v)).eqTrans
    (padd_zero_right p N hp hX))

def args (p N w : PTm n) := pairT (pairT p N) w

def step (rev : Bool) (p N X v : PTm n) :=
  plus p N X (if rev then minus p N v else v)

theorem subst_step {m : ℕ} (σ : Fin n → PTm m) (rev : Bool) (p N X v : PTm n) :
    Syn.subst σ (step rev p N X v) = step rev (Syn.subst σ p) (Syn.subst σ N)
      (Syn.subst σ X) (Syn.subst σ v) := by
  cases rev <;> simp only [step,Bool.false_eq_true,if_false,if_true,subst_plus,subst_minus]

def translate (rev : Bool) (d : PTm 2) : PTm 2 :=
  let j := fstT (sndT (var 1))
  let a := sndT (sndT (var 1))
  let p := fstT (fstT a)
  let N := sndT (fstT a)
  let v := inst2 d (fstT (var 1)) (pairT j (sndT a))
  step rev p N (var 0) v

ipra_subst args

theorem translate_at (rev : Bool) (d : PTm 2) (p N j w Z X : PTm n) :
    Γ ⊢[PRAAx] inst2 (translate rev d) X (pairT Z (pairT j (args p N w))) ≐
      step rev p N X (inst2 d Z (pairT j w)) := by
  unfold args
  change Γ ⊢[PRAAx] Syn.subst ![X,pairT Z (pairT j (pairT (pairT p N) w))] (translate rev d) ≐ _
  simp only [translate,subst_step,subst_inst2,subst_pairT,subst_fstT,subst_sndT,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_rw [fst_pair,snd_pair,fst_pair,snd_pair,fst_pair,snd_pair,fst_pair,snd_pair]
    using [subst_step,subst_inst2]

theorem reverse_at (d : PTm 2) (j w Z : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (hX : Γ ⊢[PRAAx] lt X (pw p N)) :
    let v := pairT Z (pairT j (args p N w))
    let Y := inst2 (translate false d) X v
    Γ ⊢[PRAAx] lt Y (pw p N) ⋏ inst2 (translate true d) Y v ≐ X := by
  have e := translate_at (Γ := Γ) false d p N j w Z X
  have a := padd_lt p N X (inst2 d Z (pairT j w)) hp
  refine .andI (lt_congr e.eqSymm (.eqRefl _) a) ?_
  refine (congrInst2 _ e (.eqRefl _)).eqTrans ((translate_at _ _ _ _ _ _ _ _).eqTrans ?_)
  exact cancel (inst2 d Z (pairT j w)) hp hX

theorem permutations (d : PTm 2) (N j w Z : PTm n) (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] embeds (translate false d) (translate true d) (pw p N) (pw p N)
      (pairT Z (pairT j (args p N w))) := by
  unfold embeds
  ipra_enter [hX] with [hp] using [subst_args]
  exact reverse_at d _ _ _ hp hX

theorem translations (d : PTm 2) (N B j w : PTm n) (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] moves (translate false d) (translate true d) (pw p N) B (pairT j (args p N w)) := by
  unfold moves
  ipra_enter [_hZ] with [hp] using [subst_args,Combinatorics.FiniteRetraction.subst_embeds]
  exact permutations _ _ _ _ _ hp

#print axioms translations

end LeanProofs.IPRA.Algebra.WordTranslations
