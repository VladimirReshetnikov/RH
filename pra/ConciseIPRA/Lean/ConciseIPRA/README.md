# `ConciseIPRA` modules

Back to [Lean README](../README.md) and [ConciseIPRA README](../../README.md).

The 113 modules in this directory (namespace `LeanProofs.ConciseIPRA`) formalize three systems and prove them mutually bi-interpretable:

1. **The native scalar core (`Native`)**: deeply embedded formulas `s = t`, `Q_y B`, and `D_{x,y} B` with the eight-rule kernel `NPrf Γ A` (equivalent to the reports' calculus `IPrf` via `iprf_iff_nprf`).
2. **`T_eq` (`Scalar`)**: intuitionistic natural deduction with equality over iterator terms, computation equations, coverage, separation, and literal-equation induction.
3. **Ordinary iPRA (`PR`)**: a function symbol for every primitive recursive definition with defining equations, successor axioms, and quantifier-free induction (`Prf PRAAx`). This is the shared object calculus used by [`IPRADerivations`](../../../Derivations/README.md).

Key headline theorems (in `BiInterpretation`, `NativeBiInterpretation`, and `NativeModels`):
- `biInterp : BiInterp TeqAx PRAAx`, `teq_iff_pra`, `pra_iff_teq`
- `native_iff_pra`, `pra_iff_native`, `native_roundTrip`, `pra_native_roundTrip`
- `native_consistent`, `teq_consistent`, `pra_consistent`, and independence of seven of the eight kernel rules.

All modules build without `sorry`, added axioms, or `native_decide`. The final theorems depend only on Lean's `propext`, `Classical.choice`, and `Quot.sound` (`T_eq ≡ iPRA` on `propext` and `Quot.sound` alone).

For the full theorem-by-theorem results table, shortening notes, proposal-by-proposal Lean status, and further questions, see [`RESULTS.md`](RESULTS.md).

### Comparing native calculi

Several reports use the same abbreviation for different proof systems.
When importing them together, use these names relative to `LeanProofs.ConciseIPRA`.

| Rules | Proof relation | Comparison theorem |
| --- | --- | --- |
| [Progressive reading](NativeProgressive.lean) | `RPrf` | [`rprf_iff_rd`](NativeProgressiveRoundTrip.lean) |
| [Crossed transport](NativeReversal.lean) | `Reversal.RPrf` | `Reversal.rprf_iff_nprf` |
| [Reconstructed introduction](NativeReconIntro.lean) | `Reconstructed.RPrf` | `Reconstructed.rprf_iff_nprf` |
| [Both matrices reconstructed](NativeReconIntro.lean) | `Reconstructed.RRPrf` | `Reconstructed.rrprf_iff_nprf` |
| [Raw reflexive base](NativeRawReflexive.lean) | `RRPrf` | `rrprf_iff_nprf` |

### Modules

| Layer | Modules | Content |
| --- | --- | --- |
| syntax and logic | `Syntax`, `Term`, `Deduction`, `Interpretation` | de Bruijn substitution, iterator terms, natural deduction, term interpretations and `BiInterp` |
| theories | `Scalar`, `PR`, `Native` | `T_eq`, iPRA, the native calculus and its soundness |
| `T_eq` arithmetic | `Lindenbaum`, `TeqArith`, `TeqParity`, `TeqCompare`, `TeqPred`, `TeqEq`, `TeqReflect`, `TeqOrder`, `TeqPair`, `TeqRec` | predecessor, reflection of equality into a term, quantifier-free induction, pairing, compilation of primitive recursion |
| `T_eq` ≡ iPRA | `ScalarToPRA`, `PRAToScalar`, `RoundTripScalar`, `RoundTripPRA`, `BiInterpretation` | the two interpretations and their composites |
| zero-normal syntax | `ZeroNormalization`, `NativeZeroNormal`, `NativeZeroStep`, `NativeZeroSeed`, `NativeZeroEval`, `NativeInitializer`, `NativeZeroReflexive`, `NativeZeroClausal` | contraction of iterators with a literal-zero counter, hereditary substitution, and the equivalence of a formula with its normal form (delivered); the kernel without the zero computation rule, `NZPrf`; reflexivity and one successor step, `NSPrf`; reflexivity and seed evaluation, `NVPrf`; six rules with one evaluation rule and the literal test, `ZEPrf`; six rules with the reflexive-base introduction, `NRPrf`; five rules with clauses, `ZCPrf`, and four schemes with uniform clauses, `ZVPrf` |
| closures in `T_eq` | `TeqClosure` | decidability of quantifier-free formulas; the criterion for agreement of the conditional and the progressive closure |
| full normal forms | `FullNormalization`, `NativeFullNormal`, `NativeInferredWitness`, `NativeVariableSubstitution`, `NativeNewestVariable`, `NativeWitnessDischarge`, `NativeFullSix`, `NativeFullFive`, `NativeNameClauses`, `NativeOpenClauses`, `NativeExportClauses`, `NativeVariableClauses` | the normalizer for both computations, defined by evaluation, with its laws and its correctness; the kernel without computation rules, `FNPrf`; the same with the opening at an inferred witness, `FOPrf`; the same with substitution for a variable as its only equality rule, `VSPrf`; six rules with Name, `NMPrf`; six rules with one introduction, `F6Prf`; five rules, `N5Prf`; three rule families with clauses, `WDPrf`; the same with the opening at an inferred witness in place of Name, `OCPrf`; the same with a deterministic discharge, `XCPrf`; five rules with clauses and substitution for the newest variable, `VCPrf` |
| derived rule | `NativeUniqueness` | uniqueness of iteration |
| uniqueness in place of induction | `UrQuotient`, `UrArith`, `UrRetract`, `UrPred`, `UrMonus`, `UrReflect` | `T_UR` (`TurAx`: `T_eq` with induction replaced by uniqueness of iteration) and its terms modulo provable equality `U Γ`; common update, addition, the right inverse, rigidity and induction for zero equations; the clocks, the modified ramp, the comparator and the predecessor; truncated subtraction, diagonal descent, the Boolean identities, the accumulator, commutativity of the maximum and reflection of equality; `Tur.eqInd` and `tur_iff_teq : (Γ ⊢[TurAx] φ) ↔ (Γ ⊢[TeqAx] φ)` |
| one occurrence | `NativeOneOccurrence` | contexts with exactly one hole (`Tm.Hole`), chains of single replacements (`Reach`), and the calculus `LPrf` of `kernel_refinement` |
| raw reflexive base | `NativeRawReflexive` | the calculus `RRPrf` of `reflexive_base` on raw terms, its structural rules by injective renaming, and the equivalence with the kernel |
| public language | `NativePublic`, `NativePublicD`, `NativePublicNecessary`, `NativeRootDetermined`, `NativeIteratorSource` | the calculus `PGPrf` with the root-determined introduction and transport at iterator sources; gatings of equations (`Gating`), the translation `pub`, the predicate `PublicBy`, and the equivalence with the kernel on translated sequents; the coloured reading and the strictness of `PGPrf` on arbitrary sequents; the calculus `RDPrf` with unrestricted transport, the progressive reading, and its strictness; the calculus `TIPrf` with the introductions of the kernel and restricted transport, and its strictness; the `Q`-free translation `pubD` |
| prefix form | `NativePrefix` | a `Q`-free formula is `k` binders `D` and one equation |
| an obstruction | `ZeroSeedObstruction` | terms with a zero-seeded recursor denote monotone functions, so the seed of the iterator cannot simply be deleted |
| progressive reading | `NativeProgressive`, `NativeProgressiveRules`, `NativeProgressiveLeibniz`, `NativeProgressiveEmbedding`, `NativeTargetClosure`, `NativeProgressiveRoundTrip`, `NativeMixedClosure` | the seven uniform rules of `uniform_progress`, `RPrf`; the reading `NFm.rd` of `Q` at a literal equation as progressivity; soundness in the kernel and in iPRA, and consistency; inside `RPrf`: substitution, weakening and cut, the equality rules, equation induction, and the Leibniz rule for all formulas; the padding translation `NFm.emb` and the equivalence `rprf_emb_iff : RPrf (Γ.map NFm.emb) A.emb ↔ NPrf Γ A`; the calculus `TQPrf` with the target-directed elimination, equivalent to `RPrf` on the same formulas; the second formula round trip and the faithfulness of the progressive reading |
| without progress | `NativeNoFixedPoint` | the seven rules other than `Q` by progress derive `0 = 1` from `S c = c`, and from every successor cycle of odd length |
| the equational calculus | `EqKernel`, `EqArith`, `EqParity`, `EqCompare`, `EqPred`, `NativeWitnessComplete` | `EqPrf` and the quotient `EQ Γ` with the interface of `Lindenbaum`; selector, addition, parity, three-cycle, ramp, factor map, comparator, saturating counter and predecessor, with equation cases in place of case splits; the embedding in `DWPrf` and the completeness of `0` and variables as witnesses |
| readings over the natural numbers | `NativeModels`, `NativeWitnessShape`, `NativeZeroSourceRefl` | evaluation of terms and formulas for a reading `Sem`; the kernel with rules switched by flags, `FPrf`, and its soundness; consistency of the three systems; independence of seven rules; the kernel with the witness of DI restricted by shape, `DWPrf`, and the incompleteness of each shape alone |
| native admissible rules | `NativeStruct`, `NativeEq`, `NativeGate` | weakening, substitution, cut, `Q`-introduction, numerical cases; equality, interderivability over a context, Leibniz and transport in every template, equation induction; selector and gate formulas |
| kernel comparison | `NativeInherited`, `NativeOneContext`, `NativeOneIntro`, `NativeDiagonal`, `NativeMirror`, `NativeSix`, `NativeMinimal`, `NativeEval`, `NativeTemplateFree`, `NativeParameter`, `NativeVariableQE`, `NativeSubstitutiveDischarge`, `NativeClausal`, `NativeClausalDiagonal`, `NativeUniformClauses`, `NativeZeroSource`, `NativeReversal`, `NativeNamedWitness`, `NativeOneBody`, `NativeEvalDischarge`, `NativeAbstraction`, `NativePartialDischarge`, `NativeNewestUse`, `NativeReplacementCalculi`, `NativeNonzeroSources`, `NativeReconIntro`, `NativeMatrixFree` | the calculus of the reports, `IPrf`, and `iprf_iff_nprf`; no literal-zero transport sources, `OPrf`, generic over the class `OKernel`, and the uncrossed rule, `UPrf`; six rules with Eval, `EPrf`; replacement without a template, `TPrf`; substitution for a parameter, `PPrf`, with injective renaming, cut and the fresh alias; QE at a variable or at `1`, `VQPrf`, with its own Leibniz rule and the countermodel for variables alone; substitutive discharge, `SDPrf`; the diagonal introduction, `GPrf`, with its own structural rules; the mirror introduction, `MiPrf` and `M6Prf`; Eval with the diagonal introduction, `SPrf`; the five-rule clause calculus, `CPrf`, with weakening, renaming and cut of assumptions; the clause calculus with the diagonal introduction, `KPrf`; uniform clause use, `VPrf`; one introduction rule, `WPrf`, generic over the class `WKernel`; both together, `MPrf`; the source restriction for uncrossed transport in an equation template, `ZPrf`, generic over the class `ZKernel`; root-reversing transport and QE, `Reversal.RPrf`; DI at a variable with a name for every term, `DNPrf`, with renaming, cut and its own Leibniz rule; one-body contexts, `OBPrf`, with conversion and access by induction on the number of binders; evaluation at the discharge, `E3Prf`; backward replacement and elimination by abstraction, `APrf`, generic over the class `AKernel` (`aprf_iff_nprf`); partial evaluation at the discharge, `PDPrf`, and uniform clauses with the diagonal introduction, `KUPrf` (`pdprf_iff_kuprf`, `kuprf_iff_kprf`); Use at the newest parameter, `XNPrf` (`xnprf_iff_xcprf`); backward replacement in the kernel and with the single introduction, `BPrf` and `B7Prf`, and template-free replacement with the single introduction, `G7Prf` (`bprf_iff_nprf`, `b7prf_iff_nprf`, `g7prf_iff_nprf`); backward replacement at sources other than the literal `0` in the kernel, with the single introduction and with elimination by abstraction, `BmPrf`, `Bm7Prf` and `AmPrf`, generic over the class `BMKernel` (`bmprf_iff_nprf`, `bm7prf_iff_nprf`, `amprf_iff_nprf`; the last settles `kern:q:aqeminus`); the introduction with a reconstructed matrix, `Reconstructed.RPrf` (`Reconstructed.rprf_iff_nprf`), and with both matrices reconstructed, `Reconstructed.RRPrf` (`Reconstructed.rrprf_iff_nprf`), generically over the class `RKernel`; the seven-rule calculus with no template and no matrix, `MFPrf` (backward replacement at nonzero sources, elimination by abstraction, reconstructed introduction; `mfprf_iff_nprf`) |
| native logic | `NativeLogic` | `⊥`, `→`, `∧`, `∨`, `∃`, `∀` as native macros with all their natural deduction rules |
| native ≡ `T_eq` ≡ iPRA | `NativeTranslate`, `NativeComposite`, `NativeRoundTrip`, `NativeBiInterpretation` | translation of derivations, both round trips, the composite with `biInterp` |

The connectives are native macros. With `sel(v, A, B)` the selector formula
(`A` at `v = 0`, `B` at a successor) and `gate(v, A)` the formula trivial at
`0` and equivalent to `A` at a successor:

    ⊥        :=  0 = S 0
    A → B    :=  Q_y sel(y, A, B)
    A ∧ B    :=  Q_y gate(y, sel(par y, A, B))      par = parity iterator
    ∃x A     :=  D_{x,y} gate(y, A(x))
    A ∨ B    :=  ∃v sel(v, A, B)
    ∀x A     :=  A(0) ∧ Q_y A(y)

