import TurmiteLean.Highways.PlateauTerminalSliding.Terminal
import Lean

-- Independent reference inventory of the plateau terminal-sliding kernel audit: a verifier-only driver that
-- scripts/verify_parity.sh runs after scripts/plateau_terminal_sliding/KernelAudit.lean has written its two files. It
-- does not import, read or run KernelAudit.lean, and it shares no state with it: it has its own copy of the three
-- encoding helpers and its own traversal, in its own process.
-- It is independent in its inputs, not in its implementation: it runs on the same toolchain and the same built
-- modules as KernelAudit.lean and calls the same library functions (Name.toString, Name.lt and collectAxioms, which
-- for an imported constant returns the list that Lean stored in the built module where one is stored).
-- The traversal enumerates the current environment afresh: every constant whose defining module lies under
-- TurmiteLean.Highways.PlateauTerminalSliding, private and generated constants included (an unproved project
-- declaration among them stops the driver, as it stops KernelAudit.lean); collectAxioms for each, its result sorted by
-- Name.lt; the order of Name.toString, with Name.lt between different names that print alike. From that traversal
-- alone the driver builds, in memory, the identity stream and the transcript that this environment requires, in the
-- conventions of KernelAudit.lean: a name is the number of its components followed, root first, by `/s:` and the
-- lower-case hexadecimal of the UTF-8 bytes of each string component or `/n:` and the decimal of each numeric one (`0`
-- alone is the anonymous name); the header `turmite-lean-kernel-identities 1 plateau_terminal_sliding N`, then for
-- i = 0 ... N-1 the record `D i NAME d DEP_1 ... DEP_d TEXT` (TEXT the hexadecimal of the record's text), then
-- `end N SUM_d SUM_TEXT_BYTES`; the transcript is every record's text followed by one LF. Nothing of this comes from
-- the two delivered files, from the producer's records, from an archived manifest or from a fixed count.
-- Only then are the two delivered files read, as bytes, from the paths in TURMITE_LEAN_REFERENCE_STREAM and
-- TURMITE_LEAN_REFERENCE_TRANSCRIPT, and each compared with its required bytes. Equal: one line on standard output
-- naming the live count. Otherwise (a difference, a variable not set, a file that cannot be read) an error under the
-- label V7 that names the first discrepancy, so that lean exits non-zero. Nothing is written.

-- The three helpers: copies of those of KernelAudit.lean (the bodies identical), renamed.
def referenceIdentityHex (s : String) : String :=
  String.join (s.toUTF8.data.toList.map fun b =>
    String.ofList (if b.toNat < 16 then '0' :: Nat.toDigits 16 b.toNat else Nat.toDigits 16 b.toNat))

def referenceIdentityComponents : Lean.Name -> List String
  | .anonymous => []
  | .str p s => referenceIdentityComponents p ++ ["s:" ++ referenceIdentityHex s]
  | .num p n => referenceIdentityComponents p ++ ["n:" ++ toString n]

def referenceIdentity (n : Lean.Name) : String :=
  String.intercalate "/" (toString (referenceIdentityComponents n).length :: referenceIdentityComponents n)

-- One record that the environment requires.
structure ReferenceRecord where
  name : Lean.Name
  identity : String
  depFields : List String
  text : String
  textHex : String
  line : String

def referenceLF : String := String.singleton (Char.ofNat 10)

def referenceOkLine (n : Nat) : String :=
  s!"Independent kernel inventory: {n} plateau terminal-sliding declarations; the delivered identity stream and transcript are the ones this environment requires."

-- Everything below serves the diagnostic only; the decision is the two byte comparisons in the command at the end.
-- An ASCII rendering of any text, for a reader: printable ASCII kept (backslash and double quote escaped), every other
-- character written as backslash-u{hex}, the whole between double quotes.
def referenceShow (s : String) : String :=
  let bs := Char.ofNat 92
  let q := Char.ofNat 34
  let body := s.toList.map fun c =>
    if c == bs then String.ofList [bs, bs]
    else if c == q then String.ofList [bs, q]
    else if decide (32 <= c.toNat) && decide (c.toNat < 127) then String.singleton c
    else String.ofList ([bs, 'u', '{'] ++ Nat.toDigits 16 c.toNat ++ ['}'])
  String.ofList [q] ++ String.join body ++ String.ofList [q]

def referenceClip (s : String) (n : Nat) : String :=
  if s.length <= n then s else String.ofList (s.toList.take n) ++ " ..."

def referenceBytesHex (b : ByteArray) : String :=
  String.join (b.data.toList.map fun x =>
    String.ofList (if x.toNat < 16 then '0' :: Nat.toDigits 16 x.toNat else Nat.toDigits 16 x.toNat))

def referenceHexValue? (c : Char) : Option Nat :=
  if decide (48 <= c.toNat) && decide (c.toNat <= 57) then some (c.toNat - 48)
  else if decide (97 <= c.toNat) && decide (c.toNat <= 102) then some (c.toNat - 87)
  else none

-- The bytes of a field of lower-case hexadecimal, or none if the field is not whole bytes of it.
def referenceUnhex? (s : String) : Option ByteArray := Id.run do
  let cs := s.toList.toArray
  if cs.size % 2 != 0 then return none
  let mut out := ByteArray.empty
  for k in List.range (cs.size / 2) do
    match (cs[2 * k]?).bind referenceHexValue?, (cs[2 * k + 1]?).bind referenceHexValue? with
    | some hi, some lo => out := out.push (UInt8.ofNat (16 * hi + lo))
    | _, _ => return none
  return some out

def referenceAfterTag (s : String) : String := String.ofList (s.toList.drop 2)

def referenceTag (s : String) : String := String.ofList (s.toList.take 2)

-- A NAME field of a delivered stream decoded into a Lean.Name, or none if it is not one in the stream's encoding.
def referenceNameOf? (field : String) : Option Lean.Name := Id.run do
  let parts := field.splitOn "/"
  let some k := (parts.headD "").toNat? | return none
  if parts.length != k + 1 then return none
  let mut n := Lean.Name.anonymous
  for p in parts.drop 1 do
    if referenceTag p == "s:" then
      let some bytes := referenceUnhex? (referenceAfterTag p) | return none
      let some s := String.fromUTF8? bytes | return none
      n := Lean.Name.str n s
    else if referenceTag p == "n:" then
      let some v := (referenceAfterTag p).toNat? | return none
      n := Lean.Name.num n v
    else
      return none
  return some n

def referenceComponentsList : Lean.Name -> List String
  | .anonymous => []
  | .str p s => referenceComponentsList p ++ ["s " ++ referenceShow s]
  | .num p v => referenceComponentsList p ++ ["n " ++ toString v]

def referenceNameShow (field : String) : String :=
  match referenceNameOf? field with
  | some n => referenceShow n.toString ++ " (components [" ++ String.intercalate ", " (referenceComponentsList n) ++ "])"
  | none => "the field " ++ referenceClip (referenceShow field) 300 ++ ", which is not a name in the stream's encoding"

def referenceNameBrief (field : String) : String :=
  match referenceNameOf? field with
  | some n => referenceShow n.toString
  | none => "the field " ++ referenceClip (referenceShow field) 120 ++ " (not a name)"

def referenceTextShow (field : String) : String :=
  match (referenceUnhex? field).bind String.fromUTF8? with
  | some t => referenceShow t
  | none => "the field " ++ referenceClip (referenceShow field) 300 ++ ", which is not the hexadecimal of a UTF-8 text"

def referenceDepsShow (fields : List String) : String :=
  match fields with
  | [] => "no dependency fields"
  | d :: ids => "d = " ++ referenceShow d ++ ": [" ++ String.intercalate ", " (ids.map referenceNameBrief) ++ "]"

def referenceFirstDifference (a b : ByteArray) : Nat :=
  let m := min a.size b.size
  ((List.range m).find? fun k => a.data[k]? != b.data[k]?).getD m

-- The index of the line (of an LF-terminated text cut into `lines`) that holds the byte at offset k.
def referenceLineAt (lines : Array String) (k : Nat) : Option Nat := Id.run do
  let mut start := 0
  for j in List.range lines.size do
    let len := (lines[j]?.getD "").toUTF8.size + 1
    if k < start + len then return some j
    start := start + len
  return none

-- The delivered bytes around offset k (at most `radius` bytes either side, cut at the nearest LF), decoded where
-- possible.
def referenceExcerpt (b : ByteArray) (k radius : Nat) : String :=
  if b.size <= k then s!"nothing (it ends at byte {b.size})"
  else
    let lo := k - min k radius
    let starts := ((List.range (k - lo)).map fun t => lo + t).filter fun j => b.data[j]? == some 10
    let s := match starts.getLast? with
      | some j => j + 1
      | none => lo
    let hi := min b.size (k + radius)
    let ends := ((List.range (hi - k)).map fun t => k + t).filter fun j => b.data[j]? == some 10
    let e := ends.head?.getD hi
    let piece : ByteArray := ByteArray.mk (((b.data.toList.drop s).take (e - s)).toArray)
    match String.fromUTF8? piece with
    | some t => s!"bytes {s} to {e}: " ++ referenceShow t
    | none => s!"bytes {s} to {e}, not UTF-8, hexadecimal " ++ referenceBytesHex piece

def referenceHeaderCount? (line : String) : Option Nat :=
  match line.splitOn " " with
  | [a, b, c, m] =>
    if a == "turmite-lean-kernel-identities" && b == "1" && c == "plateau_terminal_sliding" then m.toNat? else none
  | _ => none

-- Where the byte at offset k lies in the required stream (its lines: header, N records, trailer).
def referenceRequiredPlace (req : Array ReferenceRecord) (requiredLines : Array String) (k : Nat) : String :=
  match referenceLineAt requiredLines k with
  | some 0 => "in the header of the required stream"
  | some j =>
    match req[j - 1]? with
    | some r => s!"in record {j - 1} of the required stream, " ++ referenceShow r.text
    | none => "in the trailer of the required stream"
  | none => "after the end of the required stream"

def referenceIsRecordLine (l : String) : Bool := (l.splitOn " ").headD "" == "D"

def referenceIdOfLine (l : String) : String := ((l.splitOn " ")[2]?).getD ""

-- The first three of a list of identities, each with its components (two names may print alike), and how many more.
def referenceNamedList (ids : List String) : String :=
  String.intercalate "; " ((ids.take 3).map referenceNameShow) ++
    (if ids.length > 3 then s!"; and {ids.length - 3} more" else "")

-- What differs between a delivered record line and the record the environment requires at the same position i.
def referenceRecordDifference (i : Nat) (dline : String) (r : ReferenceRecord) (requiredIds : List String) :
    List String :=
  let fs := (dline.splitOn " ").toArray
  let intro := s!"The first record that differs is at position i = {i}. The environment requires there the record of " ++
    referenceNameShow r.identity ++ ", dependencies " ++ referenceDepsShow r.depFields ++ ", text " ++
    referenceShow r.text ++ "."
  if fs[0]? != some "D" || fs.size < 5 then
    [intro, "The delivered line there is not a record line (framing): " ++ referenceClip (referenceShow dline) 300 ++ "."]
  else
    let dIndex := fs[1]?.getD ""
    let dId := fs[2]?.getD ""
    let dDeps := (fs.toList.drop 3).dropLast
    let dText := fs.back?.getD ""
    let part :=
      if dIndex != toString i then
        "The part that differs there is the index: delivered " ++ referenceShow dIndex ++ s!", required {i}."
      else if dId != r.identity then
        "The part that differs there is the declaration identity: delivered " ++ referenceNameShow dId ++ ", required " ++
          referenceNameShow r.identity ++ "."
      else if dDeps != r.depFields then
        "The part that differs there is the dependency identities: delivered " ++ referenceDepsShow dDeps ++
          ", required " ++ referenceDepsShow r.depFields ++ "."
      else if dText != r.textHex then
        "The part that differs there is the text: delivered " ++ referenceTextShow dText ++ ", required " ++
          referenceShow r.text ++ "."
      else
        "The part that differs there is the framing of the line: delivered " ++ referenceClip (referenceShow dline) 300 ++
          ", required " ++ referenceClip (referenceShow r.line) 300 ++ "."
    let association :=
      if dId != r.identity && requiredIds.contains dId then
        match requiredIds.findIdx? fun x => x == dId with
        | some at_ => [s!"The delivered identity there is a record of the environment, which the environment requires at position {at_}: the ordered association differs."]
        | none => []
      else []
    [intro, part] ++ association

-- The diagnostic of a delivered identity stream that is not the required one: the counts, the header, the first record
-- that differs and what differs in it, the records of the environment that the delivered stream lacks and those it has
-- in excess, and the framing after the records.
def referenceStreamDiagnostic (req : Array ReferenceRecord) (requiredText : String) (required delivered : ByteArray) :
    List String := Id.run do
  let n := req.size
  let k := referenceFirstDifference delivered required
  let requiredLines := ((requiredText.splitOn referenceLF).dropLast).toArray
  let mut out : List String :=
    [s!"V7: the delivered identity stream is not the one this environment requires: {delivered.size} bytes delivered, {required.size} required; the first difference at byte offset {k}, " ++ referenceRequiredPlace req requiredLines k ++ "."]
  let some text := String.fromUTF8? delivered
    | return out ++ [s!"The delivered stream is not valid UTF-8, so it is no stream of this format; the environment requires N = {n} records. The delivered bytes there: " ++ referenceExcerpt delivered k 40 ++ "."]
  match (delivered.data.toList.findIdx? fun x => !(x == 10 || (decide (32 <= x.toNat) && decide (x.toNat < 127)))) with
  | some bad => out := out ++ [s!"The delivered stream holds a byte that is not printable ASCII or LF at offset {bad}, which no stream of this format holds."]
  | none => pure ()
  let dl := text.splitOn referenceLF
  let header := dl.headD ""
  let body := dl.drop 1
  let dRecords := (body.takeWhile referenceIsRecordLine).toArray
  let rest := body.dropWhile referenceIsRecordLine
  let deliveredIds := dRecords.toList.map referenceIdOfLine
  let requiredIds := req.toList.map fun r => r.identity
  let requiredHeader := requiredLines[0]?.getD ""
  match referenceHeaderCount? header with
  | some m => out := out ++ [s!"Counts: the delivered header states N = {m} and is followed by {dRecords.size} record lines; the environment requires N = {n}."]
  | none => out := out ++ ["Counts: the delivered first line is not a header of this format (" ++ referenceClip (referenceShow header) 200 ++ s!") and is followed by {dRecords.size} record lines; the environment requires N = {n}."]
  if header != requiredHeader then
    out := out ++ ["The header differs (framing or count): delivered " ++ referenceClip (referenceShow header) 300 ++ ", required " ++ referenceShow requiredHeader ++ "."]
  let width := max dRecords.size n
  match (List.range width).find? (fun i => dRecords[i]? != (req[i]?.map fun r => r.line)) with
  | none => out := out ++ ["The record lines are, one by one, the ones this environment requires."]
  | some i =>
    match dRecords[i]?, req[i]? with
    | some dline, some r => out := out ++ referenceRecordDifference i dline r requiredIds
    | none, some r =>
      out := out ++ [s!"The first record that differs is at position i = {i}: the delivered records end there ({dRecords.size} delivered), so the delivered stream lacks the environment's record {i}, " ++ referenceNameShow r.identity ++ ", text " ++ referenceShow r.text ++ s!", and the {n - i - 1} after it."]
    | some dline, none =>
      let dId := referenceIdOfLine dline
      out := out ++ [s!"The first record that differs is at position i = {i}, after the environment's last record: the delivered stream holds one more record line, " ++ (if requiredIds.contains dId then "whose identity is already a record of the environment: " else "whose identity no constant of the environment has: ") ++ referenceNameShow dId ++ "."]
    | none, none => pure ()
  let lacked := requiredIds.filter fun x => !(deliveredIds.contains x)
  let excess := deliveredIds.filter fun x => !(requiredIds.contains x)
  if !lacked.isEmpty then
    out := out ++ [s!"The delivered stream lacks {lacked.length} record(s) of the environment: " ++ referenceNamedList lacked ++ "."]
  if !excess.isEmpty then
    out := out ++ [s!"The delivered stream holds {excess.length} record(s) in excess, whose identity no constant of the environment has: " ++ referenceNamedList excess ++ "."]
  let requiredTrailer := requiredLines[n + 1]?.getD ""
  match rest with
  | [] => out := out ++ ["The delivered stream ends without a trailer (framing); required " ++ referenceShow requiredTrailer ++ "."]
  | t :: after =>
    if t != requiredTrailer then
      out := out ++ ["The trailer differs (framing or totals): delivered " ++ referenceClip (referenceShow t) 300 ++ ", required " ++ referenceShow requiredTrailer ++ "."]
    match after with
    | [""] => pure ()
    | [] => out := out ++ ["The delivered stream does not end with an LF after its trailer (framing)."]
    | more => out := out ++ [s!"After its trailer the delivered stream holds {more.length - 1} more line(s) (framing), the first " ++ referenceClip (referenceShow (more.headD "")) 200 ++ "."]
  return out

-- The diagnostic of a delivered transcript that is not the required one.
def referenceTranscriptDiagnostic (texts : Array String) (required delivered : ByteArray) : List String :=
  let k := referenceFirstDifference delivered required
  let place := match referenceLineAt texts k with
    | some i => s!"At that offset the required transcript holds record {i}: " ++ referenceShow (texts[i]?.getD "") ++ " followed by one LF."
    | none => s!"At that offset the required transcript has ended (after all {texts.size} records); the delivered one continues."
  [s!"V7: the delivered transcript is not the one this environment requires: {delivered.size} bytes delivered, {required.size} required; the first difference at byte offset {k}.",
   place,
   "The delivered transcript there: " ++ referenceExcerpt delivered k 200 ++ "."]

-- A delivered file, by the path in an environment variable; the reason in words if it cannot be had.
def referenceRead (var : String) : IO (Except String ByteArray) := do
  match (<- IO.getEnv var) with
  | none => return .error s!"{var} is not set"
  | some path =>
    match (<- (IO.FS.readBinFile path).toBaseIO) with
    | .ok bytes => return .ok bytes
    | .error e =>
      let why := String.intercalate " " ((toString e).splitOn referenceLF)
      return .error (s!"{var} names " ++ referenceShow path ++ ", which cannot be read (" ++ why ++ ")")

open Lean Elab Command in
run_cmd do
  let env <- getEnv
  let selected (n : Name) : Bool :=
    match env.getModuleIdxFor? n with
    | some idx =>
      match env.header.moduleNames[idx.toNat]? with
      | some m => (`TurmiteLean.Highways.PlateauTerminalSliding).isPrefixOf m
      | none => false
    | none => false
  let names := (env.constants.toList.map Prod.fst).filter selected
  let names := names.toArray.qsort (fun a b => decide (a.toString < b.toString) || (a.toString == b.toString && Name.lt a b))
  let mut req : Array ReferenceRecord := #[]
  let mut dependencyTotal := 0
  let mut textTotal := 0
  for name in names do
    if let some (.axiomInfo _) := env.find? name then
      throwError "V7: the independent inventory stops: unproved project declaration: {name}"
    let used <- collectAxioms name
    let used := used.qsort Name.lt
    let text := if used.isEmpty then "'" ++ name.toString ++ "' does not depend on any axioms"
      else "'" ++ name.toString ++ "' depends on axioms: [" ++ String.intercalate ", " (used.map Name.toString).toList ++ "]"
    let depFields := toString used.size :: (used.map referenceIdentity).toList
    let line := String.intercalate " " (["D", toString req.size, referenceIdentity name] ++ depFields ++ [referenceIdentityHex text])
    req := req.push { name := name, identity := referenceIdentity name, depFields := depFields, text := text,
                      textHex := referenceIdentityHex text, line := line }
    dependencyTotal := dependencyTotal + used.size
    textTotal := textTotal + text.toUTF8.size
  let requiredStream := String.intercalate referenceLF
    ([s!"turmite-lean-kernel-identities 1 plateau_terminal_sliding {req.size}"] ++ (req.map fun r => r.line).toList
      ++ [s!"end {req.size} {dependencyTotal} {textTotal}"]) ++ referenceLF
  let texts := req.map fun r => r.text
  let requiredTranscript := String.join (texts.toList.map fun t => t ++ referenceLF)
  let requiredStreamBytes := requiredStream.toUTF8
  let requiredTranscriptBytes := requiredTranscript.toUTF8
  -- Only now, with the required stream and transcript complete, are the delivered files read.
  let streamRead <- referenceRead "TURMITE_LEAN_REFERENCE_STREAM"
  let transcriptRead <- referenceRead "TURMITE_LEAN_REFERENCE_TRANSCRIPT"
  let transcriptStatus := match transcriptRead with
    | .error why => "The delivered transcript cannot be compared: " ++ why ++ "."
    | .ok bytes =>
      if bytes == requiredTranscriptBytes then "The delivered transcript is the one this environment requires."
      else s!"The delivered transcript is not the one this environment requires: its first difference is at byte offset {referenceFirstDifference bytes requiredTranscriptBytes}."
  match streamRead with
  | .error why =>
    throwError (String.intercalate referenceLF
      [s!"V7: the identity stream cannot be compared: " ++ why ++ s!"; the environment requires N = {req.size} records.", transcriptStatus])
  | .ok streamBytes =>
    if streamBytes != requiredStreamBytes then
      throwError (String.intercalate referenceLF
        (referenceStreamDiagnostic req requiredStream requiredStreamBytes streamBytes ++ [transcriptStatus]))
    match transcriptRead with
    | .error why =>
      throwError ("V7: the transcript cannot be compared: " ++ why ++ s!"; the delivered identity stream is the one this environment requires (N = {req.size}).")
    | .ok transcriptBytes =>
      if transcriptBytes != requiredTranscriptBytes then
        throwError (String.intercalate referenceLF
          (referenceTranscriptDiagnostic texts requiredTranscriptBytes transcriptBytes
            ++ [s!"The delivered identity stream is the one this environment requires (N = {req.size})."]))
      logInfo (referenceOkLine req.size)
