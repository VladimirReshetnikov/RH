import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGainPrice

/-! Select the greatest integral ceiling exponent affordable at the
earlier mesh. All gain rows are fixed before the norm or its prime
support is known. The explicit cutoff then covers both supports. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainCeiling

open_ipra
open LeanProofs.IPRA.Analysis
open Products (fact)
open GammaEulerMesh (factorial_positive)
open RationalMonicScalarNorm (norm)
open TerminalGainFold (weighted)
open TerminalGainPrice (charge harmonic target)
open TerminalGainRounding (floor floor_bounds)
open TerminalGainTable (table)
open TerminalOrbitCeiling (Data)
open TerminalSignedHeight (support)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem floor_maximal (a u : ZT n) (D : PTm n) (hD : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] zle (ZT.ofNat D*u) a) :
    Γ ⊢[PRAAx] zle u (floor a D) := by
  let A := a.pos+monus (a.neg*D) a.neg
  have shift := eq_add_of_le (le_congr (Common.mul_one_right a.neg) (.eqRefl _)
    (mul_le_mul_left a.neg hD))
  have clear : Γ ⊢[PRAAx] le (D*(u.pos+a.neg)) (A+D*u.neg) := by
    apply le_of_comb (zsl h) ?_ (nn_zsl h)
    have e := natEq shift
    rw [zsl_def,ZT.toZ_mul,ZT.toZ_ofNat]
    simp only [A,ZT.toZ,Q.mk_add,Q.mk_mul,map_add,map_mul] at e ⊢
    linear_combination -e
  have next : Γ ⊢[PRAAx] lt A (D*succ (quo A D)) := Division.lt_mul_succ_quo (Common.pos_of_one_le hD)
  change Γ ⊢[PRAAx] le (u.pos+a.neg) (quo A D+u.neg)
  ipra_cases (lt_or_le (quo A D+u.neg) (u.pos+a.neg)) as [bad,ok] with [clear,next]
  · refine le_lt_absurd _ clear ?_
    change _ ⊢[PRAAx] le (succ (A+D*u.neg)) (D*(u.pos+a.neg))
    ipra_le sl next + 𝔞 D * sl bad
  · exact ok

def credit (D L : PTm n) (g : ZT n) := ZT.ofNat D*g-ZT.ofNat (two*fact L)

def optimal (S D L : PTm n) (g b : ZT n) :=
  b-ZT.ofNat one+floor (credit D L g) (S*fact L)

theorem fits (S D L : PTm n) (g b : ZT n) (hS : Γ ⊢[PRAAx] le one S) :
    Γ ⊢[PRAAx] zle (target S L one (optimal S D L g b) b) (ZT.ofNat D*g) := by
  have h := (floor_bounds (credit D L g) (S*fact L)
    (Common.one_le_mul _ _ hS (factorial_positive L))).andE₁
  unfold target optimal
  unfold credit at h ⊢
  ipra_zle zsl h

theorem greatest (S D L : PTm n) (g b v : ZT n) (hS : Γ ⊢[PRAAx] le one S)
    (h : Γ ⊢[PRAAx] zle (target S L one v b) (ZT.ofNat D*g)) :
    Γ ⊢[PRAAx] zle v (optimal S D L g b) := by
  have hv : Γ ⊢[PRAAx] zle (ZT.ofNat (S*fact L)*(v+ZT.ofNat one-b)) (credit D L g) := by
    unfold target at h
    unfold credit
    ipra_zle zsl h
  have lower := floor_maximal _ _ _ (Common.one_le_mul _ _ hS (factorial_positive L)) hv
  unfold optimal
  ipra_zle zsl lower

def horizon (a : ZB) (N D : PTm 1) := charge a N (var 0) D*N

def gain (a : ZB) (N D : PTm 1) := (weighted a (harmonic a N D)).sum N (var 0)

def exponent (S D : PTm 1) (a : ZB) (N : PTm 1) (b : ZT 1) :=
  optimal S D (horizon a N D) (gain a N D) b

def chosen (F G S m D : PTm 1) (a : ZB) (N : PTm 1) (b : ZT 1) : Data :=
  ⟨F,G,table a N (support (norm F G m) S N) (var 0),N,S,m,D,exponent S D a N b⟩

theorem price (F G S m D : PTm 1) (a : ZB) (N : PTm 1) (b : ZT 1) {Δ : List (Fm PTm 1)}
    (hS : Δ ⊢[PRAAx] le one S) (hm : Δ ⊢[PRAAx] le one m) (hD : Δ ⊢[PRAAx] le one D) :
    Δ ⊢[PRAAx] (chosen F G S m D a N b).price b :=
  TerminalGainPrice.paid a N (support (norm F G m) S N) D S m _ b hD hm
    (le_add_left _ _) (fits S D (horizon a N D) (gain a N D) b hS)

#print axioms greatest
#print axioms price

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainCeiling
