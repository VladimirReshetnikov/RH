import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexStatic

/-! The inverse determinants may have different signed costs. Only their
sum must fit the allowance at each embedding. For nonnegative rows
one can also assign the full effective index to each inverse. -/

set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 7500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexSplit

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (sequence_length)
open Primes (prime)
open RationalMonicSplitProduct (productRemainder)
open RationalPrimeValuation (ratio)
open SignedGammaWindowSelection.Grid (scalarAt)
open TerminalCorrectedGram (Data)
open TerminalCrossScalar (rows shaped)
open TerminalIndexEffective (request)
open TerminalOriginalPrimeExponent (SourceData)

variable {n : ℕ} {Γ : List (Fm PTm n)} (s : SourceData) (P τ h r u : PTm 1)

def scaled (j : PTm n) (v : ZT n) : ZT n := ⟨j*v.pos,j*v.neg⟩

theorem matched_signed (G V : ZB) (a : Data n) (p x L R U W : PTm n) (l b : ZT n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one a.degree)
    (cols : Γ ⊢[PRAAx] TerminalWeightedPrice.pair p (scalar p (-s.rounded.val p x))
      (scalarAt r x) a.modulus a.degree L R a.rowCount a.columnCount a.entryDegree)
    (left : Γ ⊢[PRAAx] TerminalWeightedCompanion.rows p (scalar p l)
      (rows U a.degree) a.degree)
    (right : Γ ⊢[PRAAx] TerminalWeightedCompanion.rows p (scalar p b)
      (rows W a.degree) a.degree)
    (paid : Γ ⊢[PRAAx] fees s P τ h u G V p x a.degree (scaled (scalarAt P x) l) (scaled (scalarAt P x) b))
    (eqs :
      let m := a.degree
      let Y := (changed a L R).D
      let Z := productRemainder a.F (rows W m) Y m
      let X := a.H (scalarAt r x)
      Γ ⊢[PRAAx] X ≐ productRemainder a.F (rows U m) Z m ⋏
        X ≐ productRemainder a.F Z (rows U m) m ⋏ Z ≐ productRemainder a.F Y (rows W m) m) :
    Γ ⊢[PRAAx] tests s P τ h r u G V a p x L R U W (scaled (scalarAt P x) l) (scaled (scalarAt P x) b) := by
  have f := TerminalLocalBasis.field _ _ _ cols.andE₁
  have pl := weighted_iteration p a.F (rows U a.degree) a.degree l.pos l.neg (scalarAt P x)
    hp hm (sequence_length _ _ _) (shaped _ _) (shaped _ _) f left
  have pb := weighted_iteration p a.F (rows W a.degree) a.degree b.pos b.neg (scalarAt P x)
    hp hm (sequence_length _ _ _) (shaped _ _) (shaped _ _) f right
  dsimp only at eqs
  dsimp only [tests,restore,scalar,scaled]
  exact .andI cols (.andI (.andI eqs.andE₁ (.andI eqs.andE₂.andE₁ pl))
    (.andI (.andI (.eqRefl _) (.andI eqs.andE₂.andE₂ pb)) paid))

private theorem covers (a u g v : PTm n) :
    Γ ⊢[PRAAx] zle (ZT.ofNat a+ZT.ofNat a)
      (ZT.ofNat (two*a)+ZT.ofNat u*ZT.ofNat g+ZT.ofNat v) := by
  ipra_zle sl (zero_le (u*g+v))

private theorem at_nat (g : PTm 2) (i y : PTm n) :
    (ZB.ofNat g).val i y = ZT.ofNat (inst2 g i y) := by
  simp only [ZB.ofNat,ZB.val,ZT.ofNat,inst2,PTm.subst_zero]

theorem both_fees (G V : PTm 2) (p x m : PTm n) :
    let i := ZT.ofNat (request s P τ h p x)
    Γ ⊢[PRAAx] fees s P τ h u (ZB.ofNat G) (ZB.ofNat V) p x m i i := by
  dsimp only [fees]
  ipra_enter [_hi]
  rw [at_nat G,at_nat V]
  exact covers (request s P τ h (Syn.shift p) (Syn.shift x)) (scalarAt u (Syn.shift x))
    (inst2 G (var 0) (pairT (Syn.shift p) (Syn.shift x)))
    (inst2 V (var 0) (pairT (Syn.shift p) (Syn.shift x)))

theorem matched (G V : PTm 2) (a : Data n) (p x L R U W : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one a.degree)
    (cols : Γ ⊢[PRAAx] TerminalWeightedPrice.pair p (scalar p (-s.rounded.val p x))
      (scalarAt r x) a.modulus a.degree L R a.rowCount a.columnCount a.entryDegree)
    (left : Γ ⊢[PRAAx] TerminalWeightedCompanion.rows p (ratio p (request s one τ h p x) zero)
      (rows U a.degree) a.degree)
    (right : Γ ⊢[PRAAx] TerminalWeightedCompanion.rows p (ratio p (request s one τ h p x) zero)
      (rows W a.degree) a.degree)
    (eqs :
      let m := a.degree
      let Y := (changed a L R).D
      let Z := productRemainder a.F (rows W m) Y m
      let X := a.H (scalarAt r x)
      Γ ⊢[PRAAx] X ≐ productRemainder a.F (rows U m) Z m ⋏
        X ≐ productRemainder a.F Z (rows U m) m ⋏ Z ≐ productRemainder a.F Y (rows W m) m) :
    let i := ZT.ofNat (request s P τ h p x)
    Γ ⊢[PRAAx] tests s P τ h r u (ZB.ofNat G) (ZB.ofNat V) a p x L R U W i i := by
  have f := TerminalLocalBasis.field _ _ _ cols.andE₁
  have l := static s P τ h p x a.F (rows U a.degree) a.degree hp hm (sequence_length _ _ _)
    (shaped _ _) (shaped _ _) f left
  have b := static s P τ h p x a.F (rows W a.degree) a.degree hp hm (sequence_length _ _ _)
    (shaped _ _) (shaped _ _) f right
  dsimp only at eqs
  dsimp only [tests,restore,scalar]
  exact .andI cols (.andI (.andI eqs.andE₁ (.andI eqs.andE₂.andE₁ l))
    (.andI (.andI (.eqRefl _) (.andI eqs.andE₂.andE₂ b)) (both_fees s P τ h u G V p x a.degree)))

#print axioms matched_signed
#print axioms both_fees
#print axioms matched

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexSplit
