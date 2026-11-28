# check_gen_v2.py -- Phase 4, step 3: checks a test output of failures_and_reruns_gen_v2.py.
# (1) The subagent's part equals, byte for byte, what the FIRST version writes from the same logs (a reference output
#     made by failures_and_reruns_gen.py in the same command, just before the test output).
# (2) The session's part equals the session's list byte for byte: the test output ends with exactly its bytes.
# (3) Between the two parts there is exactly one heading: it begins with a newline and "STATED BY THE SESSION", ends
#     with one blank line, and names the list's size and sha256.
# (4) The lengths add up: nothing else is in the file.
# Reads only; writes nothing (its report goes to standard output). Usage:
#   python3 -I check_gen_v2.py TEST_OUT V1_REFERENCE_OUT SESSION_LIST
import hashlib, sys

test_p, ref_p, sess_p = sys.argv[1:4]
test = open(test_p, 'rb').read()
ref = open(ref_p, 'rb').read()
sess = open(sess_p, 'rb').read()
sha = hashlib.sha256(sess).hexdigest()

ok1 = len(ref) > 0 and test.startswith(ref)
tail = test[len(ref):] if ok1 else b''
ok2 = len(sess) > 0 and tail.endswith(sess)
mid = tail[:len(tail) - len(sess)] if ok2 else b''
ok3 = (mid.startswith(b'\nSTATED BY THE SESSION') and mid.endswith(b'\n\n') and mid.count(b'\n\n') == 1
       and (str(len(sess)) + ' bytes, sha256 ' + sha).encode('ascii') in mid)
ok4 = ok1 and ok2 and len(test) == len(ref) + len(mid) + len(sess)
part = test[len(test) - len(sess):] if ok2 else b''

print(f'test output {test_p.rsplit("/", 1)[-1]}: {len(test)} bytes, sha256 {hashlib.sha256(test).hexdigest()}')
print(f'(1) the subagent\'s part equals the first version\'s output ({len(ref)} bytes, sha256 '
      f'{hashlib.sha256(ref).hexdigest()}): {ok1}')
print(f'(2) the session\'s part equals {sess_p.rsplit("/", 1)[-1]} byte for byte ({len(sess)} bytes, sha256 {sha}; '
      f'the part: sha256 {hashlib.sha256(part).hexdigest()}): {ok2}')
print(f'(3) exactly one heading between them ({len(mid)} bytes), beginning "STATED BY THE SESSION" and naming the '
      f'list\'s size and sha256: {ok3}')
print(f'(4) the lengths add up ({len(ref)} + {len(mid)} + {len(sess)} = {len(test)}): {ok4}')
ok = ok1 and ok2 and ok3 and ok4
print('RESULT: ' + ('PASS' if ok else 'FAIL'))
sys.exit(0 if ok else 1)
