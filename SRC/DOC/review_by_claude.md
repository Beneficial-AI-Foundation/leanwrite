# 对 specification-review.md 的复核（Claude）

日期：2026-12-11。对象：[specification-review.md](specification-review.md) 及其证据文件 [specification-review-witnesses.lean.txt](specification-review-witnesses.lean.txt)。

## 结论

同意原审查的主结论和 R1–R5 的发现。原审查在五处偏宽松，见下文 C1–C5。这五处都是规格覆盖或描述措辞的问题，不是已确认的生产缺陷。

依据仅为源码、规格、证明和原审查文件；未读取三个禁止访问的 notes 文件。

## 本次重新核验的内容

| 项目 | 结果 |
|---|---|
| `make test-proofs` | 通过：71 个规格、71 个公开证明、58 PRIMARY、13 SECONDARY、28 条依赖边，仅标准公理 |
| 证据文件 `tmp/spec-review/WeaknessAudit.lean` | 与 `specification-review-witnesses.lean.txt` 逐字节相同；在 warnings as errors 下通过 Lean，无 `sorryAx` |
| 25 个替代命题（19 PRIMARY、6 SECONDARY） | 逐条对照原规格阅读：只替换了被审查的操作，量词、假设、结论未变 |
| 逐项索引表 | 71 行，与规格文件一致 |
| C1–C5 的补充检查 | 文末列出的 3 个 Lean 检查通过，文件放在仓库之外 |

以上是证明检查和审查实验，不是应用测试。没有运行应用测试或 GUI 测试。没有修改生产 CODE/SPEC/PROOF、catalog 或依赖图。和原审查一样，没有比较本地源码与证书快照的逐字节一致性。

## 对 R1–R5 的逐条意见

• 1. R1：单个字符能恢复，整份文件还需要单独证明。 Unicode 规格证明了某些字符能正确编码和解码。把保存器换成一个只写 null 的版本，这些字符规格依然成立，因
     为它们根本没调用保存器。表格应写明它们和 R1 的关系：它们证明了字符层面的性质，整份文件能否保存后重开仍是另一个问题。
 
  2. 选区下标的那条证明很弱。 select_indices_safe 证明的是一个简单的数字关系。只要选区起点不超过文档长度，这个关系就自动成立。它没有检查选择命令实际读取
     了哪个下标。
 
  3. 换样式后文字不变，不能算作验证了加粗命令。 restyle_characters 只说明：如果只改每个字符的样式，提取出来的纯文本就不变。它没有运行加粗等命令，也就没有
     检查这些命令改了哪些字、改成了什么样式。
 
  4. 做两次和做一次一样，不能说明第一次做成了。比如，把加粗设为 true 一次和两次结果一样，可能是因为两次都没改样式。要确认加粗值确实设对，还得看 `setStyle_value`。

  5. 校验器拒绝所有输入，也能满足“接受的输入都合法”。 比如，页面校验的规格说“只要接受，页面尺寸就在允许范围内”。一个把合法尺寸也统统拒绝的校验器，仍然符
     合这句话。批注校验也有同样的缺口。
 
## 规格怎么改：R1–R5 的前后对照

每组 Lean 伪代码用「前」简写现有命题，用「后」给出建议新增或加强的命题。为便于对照，「前」选取相关条款。「后」里的 `Saveable`、`ValidReplace` 和 `expectedRange` 等条件或参考结果还需独立定义。

### R1 保存并重开

**现在**：证明某些 Unicode 字符可以正确编码和解码，也证明原生格式会忽略选区等临时状态。

```lean
-- 前：改选区不影响原生保存结果
def BeforeR1 : Prop :=
  ∀ (s : Snapshot) (a b : Nat),
    nativeFile { s with first := a, last := b } = nativeFile s
```

**补上**：对每个满足保存条件的快照，重开必须成功，并保留约定要保存的内容。

```lean
-- 后：增加保存再重开的内容保证
def AfterR1 : Prop :=
  ∀ (s : Snapshot), Saveable s →
    ∃ reopened, readNative (nativeFile s) = .ok reopened ∧
      persistentContent reopened = persistentContent s
```

例如，保存“你好”，重开后仍得读到“你好”。第一步可以只比较 `plainText`，再扩展到支持的样式、页面、批注、命名样式和修订。保存条件要明确内容和元数据的限制、RTF 2 MB（包括修订中的旧文字）和 native 10 MB 上限。选区、后续输入样式和撤销历史不参与比较。`Saveable` 不能靠“重开成功”来定义，否则一个总是保存失败的实现可以让条件对所有输入都不成立。

### R2 格式请求生效

**现在**：成功修改格式后，文字和字数保持原样。

```lean
-- 前：setInline 如果成功，文字和字数不变
def BeforeR2 : Prop :=
  ∀ e patch next, e.setInline patch = .ok next →
    plainText next.now.doc = plainText e.now.doc ∧
    next.now.doc.size = e.now.doc.size

-- 后：以显式设置加粗为例，合法请求必须生效
def AfterR2 : Prop :=
  ∀ e, ValidSelection e →
    ∃ next, e.setInline boldTruePatch = .ok next ∧
      plainText next.now.doc = plainText e.now.doc ∧
      next.now.doc.size = e.now.doc.size ∧
      (∀ i, i < e.now.doc.size →
        styleAt next i =
          if e.now.first ≤ i ∧ i < e.now.last
          then { styleAt e i with bold := true }
          else styleAt e i) ∧
      next.now.typing = { e.now.typing with bold := true }

-- 段落复制的另一条补强
def AfterCopyParagraph : Prop :=
  ∀ target source,
    paragraphFields (copyParagraph target source) = paragraphFields source ∧
    inlineFields (copyParagraph target source) = inlineFields target
```

**补上**：例如，对有效的非空选区显式请求 `bold := true`。操作成功后，选区内每个字符的加粗值都是 `true`，选区外的样式和选区内的其他字段保持原样。只有光标时，文字样式保持原样，后续输入样式的加粗值变为 `true`。

段落命令按受影响的段落规定范围。复制段落设置时，结果的段落字段等于来源，内联字段等于原目标。例如来源居中、目标用 12 磅字，结果应居中且仍用 12 磅字。规范化则应保证同一段内的段落字段一致。原有的不改字规格继续保留。

### R3 批注保留和删除

**现在**：只检查留下来的批注，例如它们的位置是否合法。

```lean
-- 前：数量不增加
def BeforeR3 : Prop :=
  ∀ marks a b n, (moveAnnotations marks a b n).size ≤ marks.size

-- 后：逐条产生应保留的批注，并按规则更新位置
def AfterR3 : Prop :=
  ∀ marks a b n, ValidAnnotationEdit marks a b n →
    moveAnnotations marks a b n =
      marks.filterMap (fun m =>
        if ShouldDelete m a b then none
        else some (withRange m (expectedRange m a b n)))

-- 空编辑的单独保证
def AfterR3Empty : Prop :=
  ∀ marks a, ValidAnnotationEdit marks a a 0 →
    moveAnnotations marks a a 0 = marks
```

`withRange` 只改位置。用 `filterMap` 写出参考结果，明确了删除规则、保留顺序，以及每个留下的原批注恰有一份输出。

**补上**：在批注 ID 唯一、范围有效的输入上，每个原批注都应有明确结果。符合删除规则的恰好被删除，其余按原顺序各保留一条，ID 不变，位置按对应类型的规则更新。比如在书签前插入两个字，书签仍在，位置向后移两格。表格等类型的边界规则需要单独写明。

可以先证明空编辑：对有效批注数组和合法位置 `a`，`moveAnnotations marks a a 0 = marks`。

### R4 合法请求成功，结果符合预期

**现在**：替换和邮件合并的大部分结果保证都从“操作已成功”出发。

```lean
-- 前：只有成功后才检查文字或记录数
def BeforeReplace : Prop :=
  ∀ e a b added next, e.replaceRich a b added = .ok next →
    plainText next.now.doc = expectedReplaceText e a b added

def BeforeMerge : Prop :=
  ∀ s records out, mergeFiles s records = .ok out →
    0 < records.size ∧ records.size ≤ 1000

-- 后：合法替换必须成功，文字和光标位置都正确
def AfterReplace : Prop :=
  ∀ e a b added, ValidReplace e a b added →
    ∃ next, e.replaceRich a b added = .ok next ∧
      plainText next.now.doc = expectedReplaceText e a b added ∧
      next.now.first = a + added.size ∧
      next.now.last = a + added.size

-- 后：合格批次每条记录生成一份文件，顺序和内容都对应
def AfterMerge : Prop :=
  ∀ s records, ValidMergeBatch s records →
    ∃ files, mergeFiles s records = .ok (.arr files) ∧
      files.size = records.size ∧
      ∀ i, i < records.size →
        MatchesRenderedRecord files[i]! s records[i]!
```

`expectedReplaceText` 是原前缀、插入文字、原后缀按顺序拼接。`MatchesRenderedRecord` 按原模板和单条记录定义预期的文档内容，不调用 `mergeFiles` 来生成预期值。

**补上**：对满足全部允许条件的请求，要求返回成功，再描述输出。

- 替换“甲乙丙”中的“乙”为“丁戊”，应成功返回“甲丁戊丙”，光标位于插入文字之后。把例子推广到任意合法输入时，要写清楚范围、大小、修订跟踪和批注或修订重叠的限制。若目标是协议层成功，还要满足 `handle` 的大小与结构检查。
- 用“你好，{{姓名}}”合并两条有效记录“张三”“李四”，应按输入顺序得到两份对应文档。只替换原模板里的占位符，记录值里的占位符样文本按字面插入。完整规格还要写明换行规范化、样式和元数据的保留或更新规则，以及批量条数和总字节上限。

### R5 验证命令计算出的结果

**现在**：派发规格规定把命令处理器给出的回复和状态转交给下一轮。

```lean
-- 前：给定处理结果，派发把它交给下一轮
def BeforeR5 : Prop :=
  ∀ e next reply k,
    dispatchReply e (.ok (next, reply)) k = k reply next

-- 后：直接检查 handle 是否把合法的替换命令算对
def AfterR5 : Prop :=
  ∀ e a b added, ValidProtocolReplace e a b added →
    ∃ next reply,
      handle e (replaceRequest a b added) = .ok (next, reply) ∧
      SuccessReply reply ∧
      plainText next.now.doc = expectedReplaceText e a b added ∧
      next.now.first = a + added.size ∧
      next.now.last = a + added.size
```

`replaceRequest` 在这里表示按实际协议编码的文字替换请求。伪代码里的 `added` 指这条请求按协议解释后的插入内容。

**补上**：以替换命令为例，直接让规格调用 `handle`。给它一条合法的替换请求，要求返回成功回复，并给出与 R4 预期文字和光标位置一致的编辑器状态。对拒绝的请求，另外规定应返回的错误和应保留的状态。文件写入、剪贴板、打印等效果各自需要对应的规格。

### C1–C5 可以怎样落到规格上

| 复核点 | 建议写法 |
|---|---|
| C1 派发 | 保留派发规格，为实际的 `handle` 调用增加命令结果规格，见 R5。 |
| C2 校验器 | 把“接受后满足部分限制”补为“接受当且仅当满足全部规则”。例如页面除了尺寸和正文区域，还要满足页眉、页脚、页码和文本检查。批注除位置外也要满足类型和字段限制。 |
| C3 强调样式 | 只针对 `bold`、`italic`、`underline` 陈述“请求的布尔值确实写入，其他字段保持”。在命令层另外陈述未知样式名会被拒绝。 |
| C4 历史 | 将说明改为“文档和 `snapshotExtras` 未变时，`commit` 保留撤销和重做历史”。这对应现有假设。 |
| C5 选择 | 对合法选区直接陈述 `select` 会成功并更新选区。若起点在文档内，后续输入样式取自起点字符。若在非空文档末尾，取自前一个字符。空文档保留原输入样式。证明中用带界下标描述被读取的字符。 |

以下 Lean 伪代码展示建议的命题。辅助谓词表示需要单独定义的规则，证明留待实现时补上。

#### C1 为实际命令写结果规格

保留派发规格，另为 `handle` 增加命令级规格。以下用普通文字替换说明。满足前提的请求必须成功，回复中的成功标志和选区须与预期一致，编辑器也须返回预期的文字和选区。

```lean
def handle_replace_result : Prop :=
  ∀ (e : Editor) (a b : Nat) (input : String),
    ValidProtocolReplace e a b input →
    let inserted := normalizeNewlines input
    (a < b ∨ inserted ≠ "\n") →
      let cursor := a + inserted.length
      ∃ next reply,
        handle e (replaceRequest a b input) = .ok (next, reply) ∧
        reply.getObjValAs? Bool "ok" = .ok true ∧
        reply.getObjValAs? Nat "first" = .ok cursor ∧
        reply.getObjValAs? Nat "last" = .ok cursor ∧
        plainText next.now.doc = expectedReplaceText e a b inserted ∧
        next.now.first = cursor ∧ next.now.last = cursor
```

`replaceRequest` 构造带 `op = "replace"`、`first`、`last` 和 `text` 的 JSON。合法性由请求格式、范围、大小和编辑限制定义。预期文字由原前缀、规范化后的插入文字和原后缀拼接得出。合法性和预期结果均独立于 `handle` 的返回值。额外前提将光标处插入单个换行的情形留给单独的规格，因为它可能续写或结束列表。这条规格从已解析的 JSON 开始，协议循环的输入解析和行大小限制仍由循环层描述。

#### C2 给验证器写出双向接受条件

```lean
def PageOK (p : PageSettings) : Prop :=
  144 ≤ p.width ∧ p.width ≤ 2880 ∧
  144 ≤ p.height ∧ p.height ≤ 2880 ∧
  p.left + p.right + 72 ≤ p.width ∧
  p.top + p.bottom + 72 ≤ p.height ∧
  (p.header.isEmpty = false → 36 ≤ p.top) ∧
  (p.footer.isEmpty = false → 36 ≤ p.bottom) ∧
  (p.numbers = true → 24 ≤ p.bottom) ∧
  p.header.length ≤ 256 ∧ p.footer.length ≤ 256 ∧
  TextOK p.header ∧ TextOK p.footer

def AnnotationOK (d : Document) (m : Annotation) : Prop :=
  m.first ≤ m.last ∧ m.last ≤ d.size ∧
  SupportedAnnotationKind m.kind ∧
  0 < m.id ∧ m.text.length ≤ 10000 ∧
  m.data.utf8ByteSize ≤ 4000000 ∧ 0 < m.level ∧ m.level ≤ 1000 ∧
  TextOK m.text ∧ AnnotationKindRules d m

def validatePage_iff : Prop :=
  ∀ p, validatePage p = .ok () ↔ PageOK p

def validateAnnotation_iff : Prop :=
  ∀ d m, validateAnnotation d m = .ok () ↔ AnnotationOK d m
```

`TextOK` 使用 `checkText_iff` 右侧的字符规则。`SupportedAnnotationKind` 列出允许的类型，`AnnotationKindRules` 写出标题、链接、图片和表格的额外限制。批注总数和书签唯一性属于 `Editor.annotate` 的规则。这两条 `↔` 同时要求接受的输入合规和合规的输入被接受。

#### C3 将强调样式规格限定到受支持的名字

```lean
inductive Emphasis where
  | bold | italic | underline

def Emphasis.name : Emphasis → String
  | .bold => "bold"
  | .italic => "italic"
  | .underline => "underline"

def expectedStyle (s : Style) (flag : Emphasis) (v : Bool) : Style :=
  match flag with
  | .bold      => { s with bold := v }
  | .italic    => { s with italic := v }
  | .underline => { s with underline := v }

def setStyle_updates_only_flag : Prop :=
  ∀ (s : Style) (flag : Emphasis) (v : Bool),
    setStyle s flag.name v = expectedStyle s flag v

def setStyle_supported_idempotent : Prop :=
  ∀ (s : Style) (flag : Emphasis) (v : Bool),
    setStyle (setStyle s flag.name v) flag.name v = setStyle s flag.name v

def format_rejects_unknown : Prop :=
  ∀ (e : Editor) (kind : String),
    (¬ ∃ flag : Emphasis, flag.name = kind) →
    e.format kind = .error "Unknown formatting command."
```

比较整个 `Style`，可以同时约束目标字段和其余字段。`format` 对合法名字执行切换。这里的布尔值赋值规格针对内部辅助函数 `setStyle`。

#### C4 让历史规格的文字对应实际前提

这里只改说明。将注释写为“当文档和 `snapshotExtras` 均未变化时，`commit` 保留撤销和重做历史”，保留下面的命题。

```lean
def unchanged_commit_history : Prop :=
  ∀ (e : Editor) (s : Snapshot),
    (s.doc == e.now.doc && snapshotExtras s == snapshotExtras e.now) = true →
    (e.commit s).past = e.past ∧ (e.commit s).future = e.future
```

#### C5 直接约束选区命令所用的输入样式

```lean
def expectedTyping (e : Editor) (a : Nat)
    (ha : a ≤ e.now.doc.size) : Style :=
  if h : a < e.now.doc.size then
    (e.now.doc[a]'h).style
  else if hPos : 0 < a then
    have hPrev : a - 1 < e.now.doc.size := by omega
    (e.now.doc[a - 1]'hPrev).style
  else
    e.now.typing

def select_updates_range_and_typing : Prop :=
  ∀ (e : Editor) (a b : Nat) (hab : a ≤ b) (hb : b ≤ e.now.doc.size),
    ∃ next, e.select a b = .ok next ∧
      next.now.first = a ∧ next.now.last = b ∧
      next.now.typing = expectedTyping e a (Nat.le_trans hab hb)
```

这条命题补足 `select_spec` 中的样式来源，并沿用 `select_succeeds_iff` 的合法范围。起点在正文内就读当前位置，位于非空文档末尾就读前一个字符，空文档沿用原输入样式。若要让实现本身也携带越界检查的证明，可将 `Editor.select` 的两处 `doc[i]!` 换成同样的带界读取，复用范围检查来取得上界。

## 原审查偏宽松的五处

### C1 R5 说得太轻：三条协议规格不约束任何命令行为

位置：`SPECS_FOR_HUMAN/Correctness/Protocol.lean:24,44,54`。

`rejected_command_preserves_state` 和 `accepted_command_uses_next` 只谈 `dispatchReply`，而 `dispatchReply` 是规格文件自己定义的辅助函数。两条命题都没有出现 `handle`，证明是 `rfl`（前者先 `subst`）。`main_uses_dispatch` 的证明也是 `rfl`，它只是把 `main` 的源码重写了一遍。

所以把 `handle` 换成任何函数，后两条命题都不受影响；原审查说“没有为此构造整套替代运行时”，其实不需要构造。索引表里“派发关系正确”这个说法成立，但容易让读者以为它们对生产行为有约束。

### C2 标准不一致：两个验证器规格和 R4 同形，却标为“范围清楚”

位置：`Stability/Validation.lean:13,21`。

`validatePage_dimensions` 和 `validateAnnotation_range` 的形状都是“如果成功，则……”，和 R4 中被标出的 `mergeFiles_record_limit`、`mergeRecord_requires_resolved_tracking` 一样。一个拒绝所有输入的验证器同时满足这两条（页面验证器的情形已用 Lean 检查）。

建议把这两条归入 R4，或者在 R4 里说明为什么区别对待。补强方向：给出接受条件的双向刻画，像 `checkText_iff` 和 `select_succeeds_iff` 那样。

### C3 `setStyle_value` / `setStyle_idempotent` 对所有字符串量化

位置：`Correctness/Formatting.lean:78,85`。

`kind` 是任意 `String`。实现里未知的 kind 一律落到 underline 分支，已检查 `setStyle {} "garbage" true` 会把 underline 设为 true。生产入口 `Editor.format` 会先拒绝未知 kind，所以这不是产品缺陷。但描述写的是“an emphasis flag”，没有提到这个兜底行为；规格等于把它一并认可了。

建议：把 `kind` 限定在 `bold`/`italic`/`underline`，或者在描述里写明未知 kind 的行为。

### C4 `unchanged_commit_history` 的描述比陈述宽

位置：`Correctness/History.lean:51`。

描述是“不改变持久化内容的 commit”。假设实际比较的是文档和 `snapshotExtras`。`nativeFile` 还保存了 `nextId` 以及修订 `before` 文本的样式，而 `snapshotExtras` 不包含这两项。已检查：`nextId` 不同的两个快照 `snapshotExtras` 相等，`nativeFile` 不相等。

在当前实现里，`nextId` 变化总是伴随批注或修订变化，所以没有找到实际触发路径。这是描述措辞问题，建议改成“文档和元数据摘要均未变化”。

### C5 `select_indices_safe` 的名字比内容强

位置：`Stability/Editing.lean:13`。

结论是由范围检查推出的纯算术事实，证明是 `checkRange_iff` 加 `omega`。命题里没有出现 `select`，也没有证明 `select` 中的 `doc[a]!` 不会触发越界。原审查标“范围清楚”可以接受，但读者不应把它理解为对 `select` 实现的索引安全证明。

## 建议的后续顺序

1. R1：先证明文字的保存/重开往返，再扩展到样式和元数据。
2. R3：空编辑保持整个批注数组，然后是删除条件的双向刻画。
3. R2：选区内样式生效、选区外样式保持。
4. R4 加 C2：替换的成功条件；验证器的双向刻画。
5. C1、C3、C4、C5：主要是描述修改，工作量小。

## 补充检查的 Lean 代码

复现：把下面内容存成任意 `.lean` 文件，执行 `bash SRC/TOOLS/lake.sh env lean <文件>`。

```lean
import LeanWriteProof
open LeanWrite

-- C3：未知 kind 落到 underline
example : (setStyle {} "garbage" true).underline = true := by decide

-- C4：extras 相同，native 文件不同。输出 (true, false)
#eval (snapshotExtras {nextId := 7} == snapshotExtras {},
       (nativeFile {nextId := 7}).compress == (nativeFile {}).compress)

-- C2：拒绝一切的页面验证器满足 validatePage_dimensions 的形状
def rejectPage (_ : PageSettings) : Except String Unit := .error "no"
example : ∀ (p : PageSettings) (_h : rejectPage p = .ok ()),
    144 ≤ p.width ∧ p.width ≤ 2880 ∧ 144 ≤ p.height ∧ p.height ≤ 2880 ∧
    p.left + p.right + 72 ≤ p.width ∧ p.top + p.bottom + 72 ≤ p.height := by
  simp [rejectPage]
```

C1 不需要额外代码：看 `Protocol.lean` 中两条命题的陈述和 `Verified.lean:314–326` 的三个 `rfl` 证明即可。
