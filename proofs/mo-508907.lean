import OMAStatements.S_mo_508907

/-! A four-dimensional counterexample to the cotransverse-map generation conjecture. -/

namespace OMA.Cube508907

open S_mo_508907

private theorem rank_shift {m n : ℕ} {f : Cube m → Cube n} (hf : Cotransverse f)
    (x : Cube m) : (f x).card = x.card + (f ∅).card := by
  induction x using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    obtain ⟨j, hj, h⟩ := hf.2 s (insert i s) ⟨i, hi, rfl⟩
    rw [h, Finset.card_insert_of_notMem hj, Finset.card_insert_of_notMem hi, ih]
    omega

theorem dim_le {m n : ℕ} {f : Cube m → Cube n} (hf : Cotransverse f) : m ≤ n := by
  have h := rank_shift hf Finset.univ
  have hle := Finset.card_le_univ (f Finset.univ)
  simp only [Finset.card_univ, Fintype.card_fin] at h hle
  omega

theorem rank_eq {n : ℕ} {f : Cube n → Cube n} (hf : Cotransverse f)
    (x : Cube n) : (f x).card = x.card := by
  have h := rank_shift hf Finset.univ
  have hle := Finset.card_le_univ (f Finset.univ)
  simp only [Finset.card_univ, Fintype.card_fin] at h hle
  rw [rank_shift hf x]
  omega

theorem symmetry_of_atoms {n : ℕ} {f : Cube n → Cube n} (hf : Cotransverse f)
    (a : Fin n → Fin n) (hs : ∀ i, f {i} = {a i}) (ha : Function.Injective a) :
    ∃ σ : Equiv.Perm (Fin n), f = symmetry σ := by
  let σ := Equiv.ofBijective a ((Finite.injective_iff_bijective).mp ha)
  refine ⟨σ, ?_⟩
  funext x
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro j hj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hj
    have hsub := hf.1.monotone (Finset.singleton_subset_iff.mpr hi)
    rw [hs] at hsub
    exact Finset.singleton_subset_iff.mp hsub
  · simp [symmetry, rank_eq hf]

end OMA.Cube508907

namespace OMA.Cube508907

private def matchesRows (a : Fin 4 → Fin 4) : Prop :=
  a 0 ≠ a 2 ∧ a 0 ≠ a 3 ∧ a 1 ≠ a 2 ∧ a 1 ≠ a 3

private def matchesColumns (b : Fin 4 → Fin 4) : Prop :=
  b 0 ≠ b 1 ∧ b 0 ≠ b 3 ∧ b 2 ≠ b 1 ∧ b 2 ≠ b 3

private def differentLabels (a b : Fin 4 → Fin 4) : Prop :=
  ∀ i j, i ≠ j → a i ≠ b j

private def sameOrder (a b : Fin 4 → Fin 4) : Prop :=
  ∀ i j, a i < a j → b i ≤ b j

private def decode (n : Fin 256) (i : Fin 4) : Fin 4 :=
  ⟨(n.val / 4 ^ i.val) % 4, Nat.mod_lt _ (by decide)⟩

private theorem decode_surjective (a : Fin 4 → Fin 4) : ∃ n, decode n = a := by
  have h0 := (a 0).isLt
  have h1 := (a 1).isLt
  have h2 := (a 2).isLt
  have h3 := (a 3).isLt
  refine ⟨⟨(a 0).val + 4 * (a 1).val + 16 * (a 2).val + 64 * (a 3).val, by omega⟩, ?_⟩
  funext i
  apply Fin.ext
  fin_cases i <;> simp [decode] <;> omega

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem pairCheck :
    ∀ m : Fin 256, let a := decode m
      matchesRows a → (a 0 = a 1 ∨ a 2 = a 3) →
      ∀ n : Fin 256, let b := decode n
        matchesColumns b → differentLabels a b → sameOrder a b → False := by
  unfold matchesRows matchesColumns differentLabels sameOrder
  decide +kernel

theorem labels_injective (a b : Fin 4 → Fin 4)
    (hab : ∀ i j, i ≠ j → a i ≠ b j)
    (ha : ∀ i j, a i = a j → i.val / 2 = j.val / 2)
    (hb : ∀ i j, b i = b j → i.val % 2 = j.val % 2)
    (hm : ∀ i j, a i < a j → b i ≤ b j) : Function.Injective a := by
  have rows : matchesRows a := by
    exact ⟨fun e => (by decide : (0:ℕ)/2 ≠ 2/2) (ha 0 2 e),
      fun e => (by decide : (0:ℕ)/2 ≠ 3/2) (ha 0 3 e),
      fun e => (by decide : (1:ℕ)/2 ≠ 2/2) (ha 1 2 e),
      fun e => (by decide : (1:ℕ)/2 ≠ 3/2) (ha 1 3 e)⟩
  have cols : matchesColumns b := by
    exact ⟨fun e => (by decide : (0:ℕ)%2 ≠ 1%2) (hb 0 1 e),
      fun e => (by decide : (0:ℕ)%2 ≠ 3%2) (hb 0 3 e),
      fun e => (by decide : (2:ℕ)%2 ≠ 1%2) (hb 2 1 e),
      fun e => (by decide : (2:ℕ)%2 ≠ 3%2) (hb 2 3 e)⟩
  obtain ⟨m, he⟩ := decode_surjective a
  obtain ⟨n, hf⟩ := decode_surjective b
  have hd : ¬(a 0 = a 1 ∨ a 2 = a 3) := by
    intro e
    apply pairCheck m (he ▸ rows) (he ▸ e) n (hf ▸ cols)
    · simpa only [he, hf, differentLabels] using hab
    · simpa only [he, hf, sameOrder] using hm
  rcases rows with ⟨e02,e03,e12,e13⟩
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [eq_comm]

end OMA.Cube508907

namespace OMA.Cube508907

open S_mo_508907

private def orderedEdgePair (i j : Fin 4) (h : i < j) : Fin 2 ↪o Fin 4 :=
  OrderEmbedding.ofStrictMono (![i, j] : Fin 2 → Fin 4) (by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all)

private theorem twoCubeCases (x : Cube 2) :
    x = ∅ ∨ x = {0} ∨ x = {1} ∨ x = Finset.univ := by
  decide +revert

theorem squareEdgeOrder (f : Cube 4 → Cube 4) (hf : Wide f) (s : Cube 4)
    (i j : Fin 4) (hij : i < j) (hi : i ∉ s) (hj : j ∉ s) :
    ∃ a b : Fin 4, a ∉ f s ∧ b ∉ f s ∧
      f (insert i s) = insert a (f s) ∧ f (insert j s) = insert b (f s) ∧ a ≤ b := by
  obtain ⟨a, ha, hai⟩ := hf.1.2 _ _ ⟨i, hi, rfl⟩
  obtain ⟨b, hb, hbj⟩ := hf.1.2 _ _ ⟨j, hj, rfl⟩
  refine ⟨a, b, ha, hb, hai, hbj, ?_⟩
  by_cases hab : a = b
  · exact hab.le
  let e := orderedEdgePair i j hij
  have he0 : e 0 = i := rfl
  have he1 : e 1 = j := rfl
  let δ : Cube 2 → Cube 4 := fun x => s ∪ x.map e.toEmbedding
  have hδ : IsFace δ := by
    refine ⟨e, s, Finset.disjoint_left.mpr ?_, fun _ => rfl⟩
    intro k hk hkr
    obtain ⟨t, _, rfl⟩ := Finset.mem_map.mp hkr
    fin_cases t
    · exact hi hk
    · exact hj hk
  have heU : (Finset.univ : Cube 2).map e.toEmbedding = {i,j} := by
    have hu : (Finset.univ : Cube 2) = {0, 1} := by decide
    rw [hu]
    simp [he0, he1]
  have hδ0 : δ ∅ = s := by simp [δ]
  have hδ1 : δ {0} = insert i s := by simp [δ, he0]
  have hδ2 : δ {1} = insert j s := by simp [δ, he1]
  have hδ3 : δ Finset.univ = insert i (insert j s) := by simp [δ, heU]
  have hft0 : f s < f (insert i s) := hf.1.1 (Finset.ssubset_insert hi)
  have hft1 : f s < f (insert j s) := hf.1.1 (Finset.ssubset_insert hj)
  have hft2 : f (insert j s) < f (insert i (insert j s)) := hf.1.1 (Finset.ssubset_insert (by simp [ne_of_lt hij, hi]))
  have hft3 : f (insert i s) < f (insert i (insert j s)) := by
    rw [Finset.insert_comm i j]
    exact hf.1.1 (Finset.ssubset_insert (by simp [ne_of_gt hij, hj]))
  have hft4 : f (insert i s) ≠ f (insert j s) := by
    intro h
    have : a ∈ insert b (f s) := by rw [←hbj, ←h, hai]; simp
    exact (Finset.mem_insert.mp this).elim hab ha
  have hdj : Function.Injective (f ∘ δ) := by
    intro x y hxy
    rcases twoCubeCases x with rfl | rfl | rfl | rfl <;>
      rcases twoCubeCases y with rfl | rfl | rfl | rfl <;>
      first | rfl |
        simp only [Function.comp_apply, hδ0, hδ1, hδ2, hδ3] at hxy
        exfalso
        first
          | exact hft0.ne hxy | exact hft0.ne' hxy
          | exact hft1.ne hxy | exact hft1.ne' hxy
          | exact hft2.ne hxy | exact hft2.ne' hxy
          | exact hft3.ne hxy | exact hft3.ne' hxy
          | exact hft4 hxy | exact hft4 hxy.symm
          | exact (hft0.trans hft3).ne hxy | exact (hft0.trans hft3).ne' hxy
  obtain ⟨d, c, _, hc⟩ := hf.2 _ δ hδ hdj
  have hc0 := hc ∅
  have hc1 := hc {0}
  have hc2 := hc {1}
  simp [hδ0] at hc0
  simp [hδ1] at hc1
  simp [hδ2] at hc2
  have hA : a = d 0 := by
    have ham : a ∈ f (insert i s) := by rw [hai]; simp
    rw [hc1] at ham
    simpa [←hc0, ha] using ham
  have hB : b = d 1 := by
    have hbm : b ∈ f (insert j s) := by rw [hbj]; simp
    rw [hc2] at hbm
    simpa [←hc0, hb] using hbm
  rw [hA,hB]
  exact d.monotone (by decide)


theorem wideAtomOrder (w : Cube 4 → Cube 4) (hw : Wide w)
    (a : Fin 4 → Fin 4) (ha : ∀ i, w {i} = {a i}) : Monotone a := by
  intro i j hij
  rcases hij.eq_or_lt with rfl | h
  · rfl
  obtain ⟨u, v, _, _, hu, hv, huv⟩ :=
    squareEdgeOrder w hw ∅ i j h (by simp) (by simp)
  have hui : u ∈ w {i} := by rw [←Finset.insert_empty, hu]; simp
  have hvj : v ∈ w {j} := by rw [←Finset.insert_empty, hv]; simp
  have huu : u = a i := by simpa [ha] using hui
  have hvv : v = a j := by simpa [ha] using hvj
  simpa [huu, hvv] using huv

theorem wideCoatomOrder (w : Cube 4 → Cube 4) (hw : Wide w)
    (b : Fin 4 → Fin 4) (hb : ∀ i, w {i}ᶜ = {b i}ᶜ) : Monotone b := by
  intro i j hij
  rcases hij.eq_or_lt with rfl | h
  · rfl
  by_cases heq : b i = b j
  · exact heq.le
  let s : Cube 4 := {i,j}ᶜ
  have his : i ∉ s := by simp [s]
  have hjs : j ∉ s := by simp [s]
  obtain ⟨u,v,_,_,hu,hv,huv⟩ := squareEdgeOrder w hw s i j h his hjs
  have his' : insert i s = {j}ᶜ := Finset.insert_compl_insert (by simpa using h.ne)
  have hjs' : insert j s = {i}ᶜ := by
    dsimp [s]
    rw [Finset.pair_comm i j]
    exact Finset.insert_compl_insert (by simpa using h.ne')
  rw [his', hb] at hu
  rw [hjs', hb] at hv
  have bi : b i ∉ w s := by
    intro hin
    have hm : b i ∈ insert v (w s) := Finset.mem_insert_of_mem hin
    rw [←hv] at hm
    simpa using hm
  have bj : b j ∉ w s := by
    intro hin
    have hm : b j ∈ insert u (w s) := Finset.mem_insert_of_mem hin
    rw [←hu] at hm
    simpa using hm
  have hbi : b i ∈ insert u (w s) := by rw [←hu]; simpa using heq
  have hbj : b j ∈ insert v (w s) := by rw [←hv]; simpa using Ne.symm heq
  have : b i = u := (Finset.mem_insert.mp hbi).resolve_right bi
  have : b j = v := (Finset.mem_insert.mp hbj).resolve_right bj
  grind

end OMA.Cube508907

namespace OMA.Cube508907
open OMA.S_mo_508907

def witness (x : Cube 4) : Cube 4 :=
  let mask := x.sum fun i => 2 ^ i.val
  let bits := ([0, 4, 4, 12, 8, 12, 12, 14, 8, 12, 12, 13, 12, 14, 13, 15] : List ℕ)[mask]?.getD 0
  Finset.univ.filter fun i => bits.testBit i.val

theorem witnessAtomPart : ∀ i j : Fin 4,
    witness {i} = witness {j} → i.val / 2 = j.val / 2 := by decide

theorem witnessCoatomPart : ∀ i j : Fin 4,
    witness (Finset.univ.erase i) = witness (Finset.univ.erase j) → i.val % 2 = j.val % 2 := by decide

theorem witness_duplicate : witness {(0 : Fin 4)} = witness {(1 : Fin 4)} := by decide

theorem witness_cotransverse : Cotransverse witness := by
  constructor
  · have h : ∀ x y : Cube 4, x < y → witness x < witness y := by decide +kernel
    exact fun _ _ => h _ _
  · unfold Step
    decide +kernel

end OMA.Cube508907

namespace OMA.Cube508907

open S_mo_508907

theorem wide_prefix (g : Cube 4 → Cube 4) (p : Equiv.Perm (Fin 4)) (hg : Wide g)
    (h : ∀ x y, (g ∘ symmetry p) x = (g ∘ symmetry p) y → witness x = witness y) :
    ∃ σ : Equiv.Perm (Fin 4), g ∘ symmetry p = symmetry σ := by
  classical
  have hats (i : Fin 4) : ∃ k : Fin 4, g {i} = {k} :=
    Finset.card_eq_one.mp (by simp [rank_eq hg.1])
  have hcoats (i : Fin 4) : ∃ k : Fin 4, g {i}ᶜ = {k}ᶜ := by
    have hx : (g {i}ᶜ)ᶜ.card = 1 := by simp [Finset.card_compl, rank_eq hg.1]
    obtain ⟨k, hk⟩ := Finset.card_eq_one.mp hx
    exact ⟨k, by simpa using congrArg (fun x : Cube 4 => xᶜ) hk⟩
  choose a ha using hats
  choose b hb using hcoats
  have hpa (i : Fin 4) : symmetry p {i} = {p i} := by simp [symmetry]
  have hpb (i : Fin 4) : symmetry p (Finset.univ.erase i) = {p i}ᶜ := by
    simp [symmetry, Finset.map_erase, Finset.compl_singleton]
  have hrow (i j : Fin 4) (hij : a (p i) = a (p j)) : i.val / 2 = j.val / 2 := by
    apply witnessAtomPart i j
    apply h
    simp only [Function.comp_apply, hpa, ha, hij]
  have hcol (i j : Fin 4) (hij : b (p i) = b (p j)) : i.val % 2 = j.val % 2 := by
    apply witnessCoatomPart i j
    apply h
    simp only [Function.comp_apply, hpb, hb, hij]
  have hcross (i j : Fin 4) (hij : i ≠ j) : a (p i) ≠ b (p j) := by
    have hsub : ({p i} : Cube 4) ⊆ {p j}ᶜ := by simp [hij.symm]
    have hmono := hg.1.1.monotone hsub
    rw [ha, hb] at hmono
    simpa [eq_comm] using hmono
  have horder (i j : Fin 4) (hij : a (p i) < a (p j)) : b (p i) ≤ b (p j) :=
    wideCoatomOrder g hg b hb ((wideAtomOrder g hg a ha).reflect_lt hij).le
  have hinj := labels_injective (a ∘ p) (b ∘ p) hcross hrow hcol horder
  have ha' : Function.Injective a := by
    intro i j hij
    obtain ⟨i, rfl⟩ := p.surjective i
    obtain ⟨j, rfl⟩ := p.surjective j
    exact congrArg p (hinj hij)
  obtain ⟨q, hq⟩ := symmetry_of_atoms hg.1 a ha ha'
  exact ⟨p.trans q, by ext x : 1; simp [hq, symmetry, Finset.map_map]⟩

end OMA.Cube508907

namespace OMA.Cube508907
open OMA.S_mo_508907

private inductive EndGenerated : (Cube 4 → Cube 4) → Prop
  | identity : EndGenerated id
  | preWide {g h : Cube 4 → Cube 4} (hg : Wide g) (hh : EndGenerated h) : EndGenerated (h ∘ g)
  | preSymm {h : Cube 4 → Cube 4} (σ : Equiv.Perm (Fin 4)) (hh : EndGenerated h) :
      EndGenerated (h ∘ symmetry σ)

private theorem generated_dim {m n} {f : Cube m → Cube n} (h : Generated f)
    (dim : ∀ {m n} {f : Cube m → Cube n}, Cotransverse f → m ≤ n) : m ≤ n := by
  induction h with
  | identity => exact le_rfl
  | preWide hg _ ih => exact (dim hg.1).trans ih
  | preSymm _ _ ih => exact ih

private theorem restrict_end {m n} {f : Cube m → Cube n} (h : Generated f)
    (dim : ∀ {m n} {f : Cube m → Cube n}, Cotransverse f → m ≤ n) :
    ∀ F : Cube 4 → Cube 4, m = 4 → n = 4 → HEq f F → EndGenerated F := by
  induction h with
  | identity n =>
    rintro F rfl _ hF
    cases hF
    exact .identity
  | @preWide m k n g h hg hh ih =>
    rintro F rfl rfl hF
    have hk : k = 4 := le_antisymm (generated_dim hh dim) (dim hg.1)
    subst k
    cases hF
    exact .preWide hg (ih _ rfl rfl HEq.rfl)
  | @preSymm m n σ h hh ih =>
    rintro F rfl rfl hF
    cases hF
    exact .preSymm σ (ih _ rfl rfl HEq.rfl)

theorem obstruction_to_generation (w : Cube 4 → Cube 4)
    (dup : w {(0 : Fin 4)} = w {(1 : Fin 4)})
    (dim : ∀ {m n} {f : Cube m → Cube n}, Cotransverse f → m ≤ n)
    (hprefix : ∀ (g : Cube 4 → Cube 4) (p : Equiv.Perm (Fin 4)),
      Wide g → (∀ x y, (g ∘ symmetry p) x = (g ∘ symmetry p) y → w x = w y) →
      ∃ σ : Equiv.Perm (Fin 4), g ∘ symmetry p = symmetry σ) :
    ¬ Generated w := by
  intro hw
  have reject {F : Cube 4 → Cube 4} (h : EndGenerated F) :
      ∀ p : Equiv.Perm (Fin 4), F ∘ symmetry p ≠ w := by
    induction h with
    | identity =>
      intro p hp
      rw [← hp] at dup
      have h01 : p (0 : Fin 4) = p 1 := by simpa [symmetry] using dup
      exact (by decide : (0 : Fin 4) ≠ 1) (p.injective h01)
    | @preWide g h hg _ ih =>
      intro p hp
      obtain ⟨σ, hσ⟩ := hprefix g p hg (fun x y hxy => by
        rw [← hp]
        exact congrArg h hxy)
      apply ih σ
      rw [← hσ]
      exact hp
    | @preSymm h σ _ ih =>
      intro p hp
      apply ih (p.trans σ)
      convert hp using 1
      ext x : 1
      simp [symmetry, Finset.map_map, Function.comp_def]
  apply reject (restrict_end hw dim w rfl rfl HEq.rfl) (Equiv.refl _)
  ext x : 1
  simp [symmetry]

end OMA.Cube508907

open OMA.Cube508907 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_508907.main) := by
  intro h
  exact obstruction_to_generation witness witness_duplicate dim_le wide_prefix
      (h 4 4 witness witness_cotransverse)
